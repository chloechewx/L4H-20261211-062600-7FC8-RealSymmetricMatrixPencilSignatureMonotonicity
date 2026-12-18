import Target

open Matrix Finset

variable {n : ℕ} {M N : Matrix (Fin n) (Fin n) ℝ}

private noncomputable def coords (h : M.IsHermitian) : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) :=
  Matrix.mulVecLin (star (h.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ))

private theorem coords_ne (h : M.IsHermitian) (x : Fin n → ℝ) (hx : x ≠ 0) :
    coords h x ≠ 0 := by
  intro z
  let U : Matrix (Fin n) (Fin n) ℝ := h.eigenvectorUnitary
  change star U *ᵥ x = 0 at z
  have hu : U * star U = 1 := Unitary.coe_mul_star_self h.eigenvectorUnitary
  apply hx
  calc
    x = (U * star U) *ᵥ x := by rw [hu, one_mulVec]
    _ = 0 := by rw [← mulVec_mulVec, z, mulVec_zero]

private theorem expand_form (h : M.IsHermitian) (x : Fin n → ℝ) (d : ℝ) :
    d * (x ⬝ᵥ (M *ᵥ x)) =
      ∑ i, (d * h.eigenvalues i) * (coords h x i)^2 := by
  let U : Matrix (Fin n) (Fin n) ℝ := h.eigenvectorUnitary
  have fact : M = U * diagonal h.eigenvalues * star U := by
    simpa [Unitary.conjStarAlgAut_apply, U, Function.comp_def] using h.spectral_theorem
  have flip : x ᵥ* U = coords h x := by
    change x ᵥ* U = star U *ᵥ x
    rw [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial, ← vecMul_transpose]
    simp
  conv_lhs => rw [fact, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, flip]
  change d * (coords h x ⬝ᵥ (diagonal h.eigenvalues *ᵥ coords h x)) = _
  rw [dotProduct, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [mulVec, dotProduct, diagonal_apply]
  ring

private theorem compare_counts (hM : M.IsHermitian) (hN : N.IsHermitian) (d : ℝ)
    (h : ∀ x, 0 < d * (x ⬝ᵥ (M *ᵥ x)) → 0 < d * (x ⬝ᵥ (N *ᵥ x))) :
    (univ.filter fun i => 0 < d * hM.eigenvalues i).card ≤
    (univ.filter fun i => 0 < d * hN.eigenvalues i).card := by
  classical
  let I := univ.filter fun i => ¬ 0 < d * hM.eigenvalues i
  let J := univ.filter fun i => 0 < d * hN.eigenvalues i
  let f : (Fin n → ℝ) →ₗ[ℝ] (I → ℝ) × (J → ℝ) :=
    (LinearMap.pi fun i : I => (LinearMap.proj i.val).comp (coords hM)).prod
      (LinearMap.pi fun j : J => (LinearMap.proj j.val).comp (coords hN))
  have inj : Function.Injective f := by
    apply (injective_iff_map_eq_zero f).mpr
    intro x hx
    by_contra nz
    have vanM (i) (hi : i ∈ I) : coords hM x i = 0 :=
      congrFun (congrArg Prod.fst hx) ⟨i, hi⟩
    have vanN (i) (hi : i ∈ J) : coords hN x i = 0 :=
      congrFun (congrArg Prod.snd hx) ⟨i, hi⟩
    have pos (i) (hi : coords hM x i ≠ 0) : 0 < d * hM.eigenvalues i :=
      Classical.byContradiction fun hn => hi (vanM i (mem_filter.mpr ⟨mem_univ i, hn⟩))
    have hp : 0 < d * (x ⬝ᵥ (M *ᵥ x)) := by
      rw [expand_form hM]
      apply Finset.sum_pos'
      · intro i _
        by_cases h0 : coords hM x i = 0
        · simp [h0]
        exact mul_nonneg (pos i h0).le (sq_nonneg _)
      · obtain ⟨i, hi⟩ := Function.ne_iff.mp (coords_ne hM x nz)
        exact ⟨i, mem_univ i, mul_pos (pos i hi) (sq_pos_of_ne_zero hi)⟩
    have hn := h x hp
    rw [expand_form hN] at hn
    apply hn.not_ge
    apply Finset.sum_nonpos
    intro i _
    by_cases hj : 0 < d * hN.eigenvalues i
    · simp [vanN i (mem_filter.mpr ⟨mem_univ i, hj⟩)]
    exact mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt hj) (sq_nonneg _)
  have hd := LinearMap.finrank_le_finrank_of_injective inj
  simp only [Module.finrank_prod, Module.finrank_pi, Fintype.card_fin,
    Fintype.card_coe] at hd
  have hc : (univ.filter fun i => 0 < d * hM.eigenvalues i).card + I.card = n := by
    simpa [I] using card_filter_add_card_filter_not (s := (univ : Finset (Fin n)))
      (fun i => 0 < d * hM.eigenvalues i)
  change _ ≤ J.card
  omega

theorem wishpool_solution : wishpool_target_prop := by
  classical
  intro n A B hA hB s t hs hst
  have ht := hs.trans_le hst
  have herm (a : ℝ) : (A + a • B).IsHermitian :=
    hA.isHermitian.add (hB.smul (by simp [IsSelfAdjoint]))
  have cmp (x : Fin n → ℝ) :
      s * (x ⬝ᵥ ((A + t • B) *ᵥ x)) ≤ t * (x ⬝ᵥ ((A + s • B) *ᵥ x)) := by
    have h0 : 0 ≤ x ⬝ᵥ (A *ᵥ x) := by simpa using hA.dotProduct_mulVec_nonneg x
    simp only [add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul]
    nlinarith [mul_nonneg (sub_nonneg.mpr hst) h0]
  have hp := compare_counts (herm t) (herm s) 1 (by
    intro x hx
    rw [one_mul] at hx ⊢
    exact pos_of_mul_pos_right (lt_of_lt_of_le (mul_pos hs hx) (cmp x)) ht.le)
  have hn := compare_counts (herm s) (herm t) (-1) (by
    intro x hx
    simp only [neg_one_mul, neg_pos] at hx ⊢
    exact neg_of_mul_neg_right (lt_of_le_of_lt (cmp x) (mul_neg_of_pos_of_neg ht hx)) hs.le)
  simp only [one_mul, neg_one_mul, neg_pos] at hp hn
  dsimp only
  rw [(herm t).roots_charpoly_eq_eigenvalues, (herm s).roots_charpoly_eq_eigenvalues]
  simp only [Multiset.filter_map, Multiset.card_map, Function.comp_apply,
    RCLike.ofReal_real_eq_id, id_eq, Finset.card_def, Finset.filter_val] at hp hn ⊢
  exact sub_le_sub (Int.ofNat_le.mpr hp) (Int.ofNat_le.mpr hn)
