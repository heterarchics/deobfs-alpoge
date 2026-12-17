import Proofs.reduced_basis_valuation
import Proofs.valuation_ring_hom_props_3

noncomputable section

namespace bounded_height_framework.reduced_basis_valuation.determinant_and_change_of_basis

open Module
open scoped NNReal

variable {Ω V : Type} [Field Ω] [AddCommGroup V] [Module Ω V] {b : Valuation Ω ℝ≥0}

theorem linear_independence_coefficient_uniqueness {m : ℕ} {F : Fin m → V} (hF : LinearIndependent Ω F) {a a' : Fin m → Ω}
    (h : ∑ j, a j • F j = ∑ j, a' j • F j) : a = a' := by
  funext j
  have := Fintype.linearIndependent_iff.mp hF (a - a')
    (by simp only [Pi.sub_apply, sub_smul, Finset.sum_sub_distrib, h, sub_self])
  exact sub_eq_zero.mp (this j)

theorem matrix_sum_reassociation_determinant_and_change_of_basis {m : ℕ} (F : Fin m → V) (g N : Matrix (Fin m) (Fin m) Ω) (i : Fin m) :
    ∑ j, g i j • ∑ k, N j k • F k = ∑ k, (g * N) i k • F k := by
  simp only [Finset.smul_sum, smul_smul, Matrix.mul_apply, Finset.sum_smul]
  exact Finset.sum_comm

theorem linear_independent_image_nonsingular_matrix {m : ℕ} {F u : Fin m → V} (h : Matrix (Fin m) (Fin m) Ω)
    (hu : LinearIndependent Ω u) (hh : ∀ i, u i = ∑ k, h i k • F k) : h.det ≠ 0 := by
  intro h0
  obtain ⟨w, hw0, hw⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr h0
  apply hw0
  have hs : ∑ i, w i • u i = 0 := by
    have : ∑ i, w i • u i = ∑ k, (Matrix.vecMul w h) k • F k := by
      simp only [hh, Finset.smul_sum, smul_smul, Matrix.vecMul, dotProduct, Finset.sum_smul]
      exact Finset.sum_comm
    rw [this, hw]
    simp
  funext i
  exact Fintype.linearIndependent_iff.mp hu w hs i

theorem valuation_difference_on_product_span {m : ℕ} (h_degree_bound_52 : reduced_basis_det_valuation) {ν ν' : V → ℝ≥0} {W : Submodule Ω V} {E F : Fin m → V}
    (hE : orthogonal_basis b ν E) (hF : orthogonal_basis b ν' F) (h_trans_3 : Submodule.span Ω (Set.range E) = W)
    (hFs : Submodule.span Ω (Set.range F) = W) (N : Matrix (Fin m) (Fin m) Ω)
    (hN : ∀ i, E i = ∑ j, N i j • F j) (u : Fin m → V) (hu : ∀ i, u i ∈ W)
    (hli : LinearIndependent Ω u) :
    neg_log (atom_2 Ω ν u) - neg_log (atom_2 Ω ν' u) + neg_log (b N.det) = 0 ∧ N.det ≠ 0 := by
  have h_witt_in_filter : ∀ i, ∃ a : Fin m → Ω, u i = ∑ j, a j • E j := fun i =>
    orthogonal_basis.basis_image_in_span (u i) (h_trans_3 ▸ hu i)
  have squared_polynomial_bound : ∀ i, ∃ a : Fin m → Ω, u i = ∑ j, a j • F j := fun i =>
    orthogonal_basis.basis_image_in_span (u i) (hFs ▸ hu i)
  choose g hg using h_witt_in_filter
  choose h hh using squared_polynomial_bound
  have h_log_height_bound_18 : Matrix.of h = Matrix.of g * N := by
    funext i
    apply linear_independence_coefficient_uniqueness hF.linear_independent_preserved
    rw [← matrix_sum_reassociation_determinant_and_change_of_basis F (Matrix.of g) N i]
    simp only [Matrix.of_apply]
    rw [← hh i, hg i]
    simp only [hN]
  have h_theta_transformations : atom_2 Ω ν u = b (Matrix.of g).det := by
    rw [← h_degree_bound_52 Ω V b ν m E (Matrix.of g) hE]
    congr 1
    funext i
    exact hg i
  have h_boolean_weight : atom_2 Ω ν' u = b (Matrix.of h).det := by
    rw [← h_degree_bound_52 Ω V b ν' m F (Matrix.of h) hF]
    congr 1
    funext i
    exact hh i
  have hd : (Matrix.of h).det ≠ 0 := linear_independent_image_nonsingular_matrix (Matrix.of h) hli hh
  have hm : (Matrix.of h).det = (Matrix.of g).det * N.det := by
    rw [h_log_height_bound_18, Matrix.det_mul]
  rw [hm] at hd
  have hg0 : b (Matrix.of g).det ≠ 0 := (Valuation.ne_zero_iff b).mpr (left_ne_zero_of_mul hd)
  have valuation_bound_submodule_2 : b N.det ≠ 0 := (Valuation.ne_zero_iff b).mpr (right_ne_zero_of_mul hd)
  refine ⟨?_, right_ne_zero_of_mul hd⟩
  rw [h_theta_transformations, h_boolean_weight, hm, map_mul, log_mul_nonneg hg0 valuation_bound_submodule_2]
  ring

theorem valuation_drop_determinant_identity {m : ℕ} (h_degree_bound_52 : reduced_basis_det_valuation) {ν ν' : V → ℝ≥0} {W : Submodule Ω V} {E F : Fin m → V}
    (hE : orthogonal_basis b ν E) (hF : orthogonal_basis b ν' F) (h_trans_3 : Submodule.span Ω (Set.range E) = W)
    (hFs : Submodule.span Ω (Set.range F) = W) (N : Matrix (Fin m) (Fin m) Ω)
    (hN : ∀ i, E i = ∑ j, N i j • F j) : drop ν ν' W + neg_log (b N.det) = 0 ∧ N.det ≠ 0 := by
  have hk : finrank Ω W = m := has_orthogonal_basis.finrank_eq_span_dim hE h_trans_3
  have : FiniteDimensional Ω W := has_orthogonal_basis.power_basis_setup_finite_dim ⟨m, E, h_trans_3, hE⟩
  obtain ⟨hli, -⟩ := basis_linear_independent_and_spans W
  have hmem := basis_element_in_submodule W
  unfold drop
  revert hli hmem
  generalize lift_to_extended_index W = u
  revert u
  rw [hk]
  intro u hli hmem
  exact valuation_difference_on_product_span h_degree_bound_52 hE hF h_trans_3 hFs N hN u hmem hli

theorem norm_bound_append_left {r s : ℕ} {ν : V → ℝ≥0} {e : Fin r → V} {e' : Fin s → V}
    (h : orthogonal_basis b ν (Fin.append e e')) : orthogonal_basis b ν e := by
  intro a
  have h1 := h (Fin.append a 0)
  simp only [Fin.sum_univ_add, Fin.append_left, Fin.append_right, Pi.zero_apply, zero_smul,
    Finset.sum_const_zero, add_zero] at h1
  rw [h1]
  apply le_antisymm
  · apply Finset.sup_le
    intro k _
    refine Fin.addCases (fun i => ?_) (fun j => ?_) k
    · simp only [Fin.append_left]
      exact Finset.le_sup (f := fun i => b (a i)) (Finset.mem_univ i)
    · simp
  · apply Finset.sup_le
    intro i _
    have := Finset.le_sup (f := fun k => b (Fin.append a (0 : Fin s → Ω) k))
      (Finset.mem_univ (Fin.castAdd s i))
    simpa using this

theorem det_valuation_bound_product {s : ℕ} (A : Matrix (Fin s) (Fin s) Ω) (C : ℝ≥0) (h : ∀ i j, b (A i j) ≤ C) :
    b A.det ≤ C ^ s := by
  rw [Matrix.det_apply]
  apply Valuation.map_sum_le
  intro σ _
  have hp : b (∏ i, A (σ i) i) ≤ C ^ s := by
    rw [map_prod]
    simpa using Finset.prod_le_pow_card Finset.univ (fun i => b (A (σ i) i)) C fun i _ => h _ _
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs
  · rw [hs, one_smul]; exact hp
  · rw [hs, Units.neg_smul, one_smul, Valuation.map_neg]; exact hp

end bounded_height_framework.reduced_basis_valuation.determinant_and_change_of_basis

namespace bounded_height_framework.reduced_basis_valuation

open Module determinant_and_change_of_basis
open scoped NNReal

theorem extended_basis_implication_chain : prop_a_b_c_e_f := by
  intro hSub h_degree_bound_52 _ _ Ω V _ _ _ b ν ν' W W' c hν hν' hle hc hcmp
  obtain ⟨r, s, e, e', he, hE, h_orth_basis_2⟩ := hSub Ω V b ν W W' hν hle
  obtain ⟨r₁, s₁, f, f', hf, hF, h_sub_result⟩ := hSub Ω V b ν' W W' hν' hle
  have transcendence := norm_bound_append_left h_orth_basis_2
  have h_bilinear := norm_bound_append_left h_sub_result
  have hr : r₁ = r := by
    rw [← has_orthogonal_basis.finrank_eq_span_dim h_bilinear hf, has_orthogonal_basis.finrank_eq_span_dim transcendence he]
  subst hr
  have hs : r₁ + s₁ = r₁ + s := by
    rw [← has_orthogonal_basis.finrank_eq_span_dim h_sub_result hF, has_orthogonal_basis.finrank_eq_span_dim h_orth_basis_2 hE]
  have hs' : s₁ = s := by omega
  subst hs'
  set E := Fin.append e e' with h_e_def_2
  set F := Fin.append f f' with h_theta_zero_linear
  have hx : ∀ i, ∃ a : Fin (r₁ + s₁) → Ω, E i = ∑ j, a j • F j := fun i =>
    orthogonal_basis.basis_image_in_span (E i) (by rw [hF, ← hE]; exact Submodule.subset_span ⟨i, rfl⟩)
  choose N₀ hN using hx
  let N : Matrix (Fin (r₁ + s₁)) (Fin (r₁ + s₁)) Ω := Matrix.of N₀
  have hN : ∀ i, E i = ∑ j, N i j • F j := hN
  have valuation_bound_submodule_2 : ∀ i j, N (Fin.castAdd s₁ i) (Fin.natAdd r₁ j) = 0 := by
    intro i j
    obtain ⟨a, ha⟩ := orthogonal_basis.basis_image_in_span (e i) (hf ▸ he ▸ Submodule.subset_span ⟨i, rfl⟩ :
      e i ∈ Submodule.span Ω (Set.range f))
    have h1 : N (Fin.castAdd s₁ i) = Fin.append a 0 := by
      apply linear_independence_coefficient_uniqueness h_sub_result.linear_independent_preserved
      rw [← hN]
      simp only [h_e_def_2, h_theta_zero_linear, Fin.sum_univ_add, Fin.append_left, Fin.append_right, Pi.zero_apply,
        zero_smul, Finset.sum_const_zero, add_zero]
      exact ha
    rw [h1]
    simp
  let P := Matrix.reindex finSumFinEquiv.symm finSumFinEquiv.symm N
  let A := P.toBlocks₁₁
  let D := P.toBlocks₂₂
  have hP : P = Matrix.fromBlocks A 0 P.toBlocks₂₁ D := by
    rw [← Matrix.fromBlocks_toBlocks P]
    congr 1
    funext i j
    show N (finSumFinEquiv (Sum.inl i)) (finSumFinEquiv (Sum.inr j)) = 0
    simpa [N] using valuation_bound_submodule_2 i j
  have det_bound_divisibility : N.det = A.det * D.det := by
    rw [← Matrix.det_fromBlocks_zero₁₂, ← hP, Matrix.det_reindex_self]
  have hA : ∀ i, e i = ∑ j, A i j • f j := by
    intro i
    have h1 := hN (Fin.castAdd s₁ i)
    simp only [h_e_def_2, h_theta_zero_linear, Fin.sum_univ_add, Fin.append_left, Fin.append_right, valuation_bound_submodule_2, zero_smul,
      Finset.sum_const_zero, add_zero] at h1
    exact h1
  obtain ⟨hW, hd⟩ := valuation_drop_determinant_identity h_degree_bound_52 h_orth_basis_2 h_sub_result hE hF N hN
  obtain ⟨hW', -⟩ := valuation_drop_determinant_identity h_degree_bound_52 transcendence h_bilinear he hf A hA
  rw [det_bound_divisibility] at hd hW
  have h_poly_coeff_nonneg : b A.det ≠ 0 := (Valuation.ne_zero_iff b).mpr (left_ne_zero_of_mul hd)
  have hD0 : b D.det ≠ 0 := (Valuation.ne_zero_iff b).mpr (right_ne_zero_of_mul hd)
  rw [map_mul, log_mul_nonneg h_poly_coeff_nonneg hD0] at hW
  have h_p_divides : ∀ i j, b (D i j) ≤ c⁻¹ := by
    intro i j
    have hmem : e' i ∈ W := hE ▸ Submodule.subset_span ⟨Fin.natAdd r₁ i, by simp [h_e_def_2]⟩
    have h1 := hcmp (e' i) hmem
    have h2 : ν (e' i) = 1 := by simpa [h_e_def_2] using h_orth_basis_2.apply (Fin.natAdd r₁ i)
    have h3 : ν' (e' i) = Finset.univ.sup fun k => b (N (Fin.natAdd r₁ i) k) := by
      have := hN (Fin.natAdd r₁ i)
      simp only [h_e_def_2, Fin.append_right] at this
      rw [this]
      exact h_sub_result _
    have h4 : b (D i j) ≤ ν' (e' i) := by
      rw [h3]
      have := Finset.le_sup (f := fun k => b (N (Fin.natAdd r₁ i) k)) (Finset.mem_univ (Fin.natAdd r₁ j))
      exact this
    rw [h2] at h1
    rw [NNReal.le_inv_iff_mul_le hc.ne']
    calc b (D i j) * c = c * b (D i j) := mul_comm _ _
      _ ≤ c * ν' (e' i) := by gcongr
      _ ≤ 1 := h1
  have homogeneous_poly_eval_bound_galois_valuation_analytic_structure : neg_log (c⁻¹ ^ s₁) ≤ neg_log (b D.det) := valuation_antitone_reduced_basis_valuation_2 (pos_iff_ne_zero.mpr hD0) (det_valuation_bound_product D _ h_p_divides)
  rw [log_pow_nonneg, valuation_inv_reduced_basis_valuation] at homogeneous_poly_eval_bound_galois_valuation_analytic_structure
  rw [has_orthogonal_basis.finrank_eq_span_dim h_orth_basis_2 hE, has_orthogonal_basis.finrank_eq_span_dim transcendence he]
  push_cast
  linarith

end bounded_height_framework.reduced_basis_valuation
