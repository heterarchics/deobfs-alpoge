import Mathlib
import Proofs.nonarchimedean_matrix_bounds

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.weight_decomposition_proximity
open Matrix
open L (parabolic_automorphism_structure)

section gen
variable {n : ℕ} {L : structure_alt_jac n} {K : Type} [Field K] {v : Val K}

theorem matrix_mul_vec_ext {A B : sq_matrix n K} (h : ∀ y, A *ᵥ y = B *ᵥ y) : A = B :=
  Matrix.toLin'.injective (LinearMap.ext fun y => by simpa [Matrix.toLin'_apply] using h y)

theorem matrix_norm_bound_monotone {ι κ : Type} {r s : ℝ} {A : Matrix ι κ K} (h : lifting_condition_integrality_embedding_bounded v r A) (e : r ≤ s) : lifting_condition_integrality_embedding_bounded v s A :=
  fun i j => (h i j).trans e
theorem vector_norm_bound_monotone {ι : Type} {r s : ℝ} {x : ι → K} (h : OpSubgroupStructure v r x) (e : r ≤ s) : OpSubgroupStructure v s x := fun i => (h i).trans e
theorem vector_norm_bound_sub {ι : Type} {r : ℝ} {x y : ι → K} (a : OpSubgroupStructure v r x) (b : OpSubgroupStructure v r y) : OpSubgroupStructure v r (x - y) := by
  rw [sub_eq_add_neg]; exact OpSubgroupStructure.add a fun i => by simpa using b i
theorem zero_vector_norm_bound {ι : Type} {r : ℝ} (h : 0 ≤ r) : OpSubgroupStructure v r (0 : ι → K) := fun i => by simpa using h

theorem weight_space_eigenvalue_char {h y : vec_2 n K} {i : ℤ} : y ∈ wt L h i ↔ ad L K h *ᵥ y = (i : K) • y := by
  simp [wt, Module.End.mem_eigenspace_iff]

theorem weight_le_implies_lo {h y : vec_2 n K} {i j : ℤ} (hj : j ≤ i) (hy : y ∈ wt L h j) : y ∈ lo L h i :=
  (le_iSup₂ (f := fun j (_ : j ≤ i) => wt L h j) j hj) hy

theorem commuting_matrix_preserves_weight_space_weight_decomposition_proximity_2 {h : vec_2 n K} {M : sq_matrix n K} (hM : M * ad L K h = ad L K h * M) {j : ℤ} {y : vec_2 n K}
    (hy : y ∈ wt L h j) : M *ᵥ y ∈ wt L h j := by
  rw [weight_space_eigenvalue_char] at *
  rw [mulVec_mulVec, ← hM, ← mulVec_mulVec, hy, mulVec_smul]

theorem commuting_matrix_preserves_low_space {h : vec_2 n K} {M : sq_matrix n K} (hM : M * ad L K h = ad L K h * M) (i : ℤ) {y : vec_2 n K}
    (hy : y ∈ lo L h i) : M *ᵥ y ∈ lo L h i := by
  have : lo L h i ≤ (lo L h i).comap M.mulVecLin := iSup₂_le fun j hj z hz => by
    simp only [Submodule.mem_comap, Matrix.mulVecLin_apply]
    exact weight_le_implies_lo hj (commuting_matrix_preserves_weight_space_weight_decomposition_proximity_2 hM hz)
  exact this hy

theorem matrix_equality_from_weight_agreement {c : ℕ} {h : vec_2 n K} (hz : bounded_representation_data L c h) {A B : sq_matrix n K}
    (e : ∀ i ∈ Set.Icc (-c : ℤ) c, ∀ y ∈ wt L h i, A *ᵥ y = B *ᵥ y) : A = B := by
  apply matrix_mul_vec_ext
  intro y
  have hle : (⨆ i ∈ Set.Icc (-c : ℤ) c, wt L h i) ≤ LinearMap.ker (A - B).mulVecLin :=
    iSup₂_le fun i hi z hz => by simp [sub_mulVec, e i hi z hz]
  have : y ∈ LinearMap.ker (A - B).mulVecLin := hle (by unfold bounded_representation_data at hz; rw [hz]; exact Submodule.mem_top)
  simpa [sub_mulVec, sub_eq_zero] using this

theorem condition_monotone_weight_decomposition_proximity {c c' : ℕ} {h : vec_2 n K} (hz : bounded_representation_data L c h) (hc : c ≤ c') : bounded_representation_data L c' h := by
  unfold bounded_representation_data at *
  exact top_unique (hz.symm.le.trans (biSup_mono fun i hi => ⟨by have := hi.1; omega, by have := hi.2; omega⟩))

theorem ad_of_matrix_vector_product {z : sq_matrix n K} (hz : z ∈ exists_commute L K) (a : vec_2 n K) : ad L K (z *ᵥ a) = z * ad L K a := matrix_mul_vec_ext fun y => by
  have hz' : ∀ x, z * ad L K x = ad L K x * z := hz
  rw [almost_complex_lattice_automorphic.L.ad_antisymmetric_simultaneous_diagonalization_lie, mulVec_mulVec, ← hz' y, ← mulVec_mulVec, almost_complex_lattice_automorphic.L.ad_antisymmetric_simultaneous_diagonalization_lie y a, mulVec_neg, neg_neg, mulVec_mulVec]

theorem group_element_diagonalizable_and_commutes {g : GL (Fin n) K} (h : g ∈ G L K) : (parabolic_automorphism_structure L g.1 ∧ parabolic_automorphism_structure L g⁻¹.1) ∧
    (∀ z ∈ exists_commute L K, z * g.1 = g.1 * z) ∧ (∀ z ∈ exists_commute L K, z * g⁻¹.1 = g⁻¹.1 * z) := by
  obtain ⟨h1, h2⟩ := Subgroup.mem_inf.1 h
  have a := (Submonoid.mem_units_iff _ _).1 h1
  have b := (Submonoid.mem_units_iff _ _).1 h2
  exact ⟨a, fun z hz => Submonoid.mem_centralizer_iff.1 b.1 z hz, fun z hz => Submonoid.mem_centralizer_iff.1 b.2 z hz⟩

theorem centralizer_of_set_element_commutes {S : Set (sq_matrix n K)} {g : GL (Fin n) K} (h : g ∈ monotone_sub S) :
    (∀ z ∈ S, z * g.1 = g.1 * z) ∧ (∀ z ∈ S, z * g⁻¹.1 = g⁻¹.1 * z) := by
  have b := (Submonoid.mem_units_iff _ _).1 h
  exact ⟨fun z hz => Submonoid.mem_centralizer_iff.1 b.1 z hz, fun z hz => Submonoid.mem_centralizer_iff.1 b.2 z hz⟩

theorem centralizer_anti_monotone {S T : Set (sq_matrix n K)} (hST : S ⊆ T) {g : GL (Fin n) K} (h : g ∈ monotone_sub T) : g ∈ monotone_sub S := by
  have b := (Submonoid.mem_units_iff _ _).1 h
  exact (Submonoid.mem_units_iff _ _).2 ⟨Submonoid.centralizer_le hST b.1, Submonoid.centralizer_le hST b.2⟩

theorem stabilizer_element_fixes_vector {x : vec_2 n K} {g : GL (Fin n) K} (h : g ∈ of_lb_and x) : g.1 *ᵥ x = x ∧ g⁻¹.1 *ᵥ x = x :=
  (Submonoid.mem_units_iff _ _).1 h

theorem contraction_group_element_properties {r : ℝ} {g : GL (Fin n) K} (h : g ∈ bounded_kernel_set L v r) : g ∈ G L K ∧ lifting_condition_integrality_embedding_bounded v 1 g.1 ∧ lifting_condition_integrality_embedding_bounded v 1 g⁻¹.1 := by
  obtain ⟨h1, h2⟩ := Subgroup.mem_inf.1 h
  have b := (Submonoid.mem_units_iff _ _).1 h2
  exact ⟨h1, b.1.1, b.2.1⟩

theorem contraction_approximation_in_low_space {h : vec_2 n K} {r : ℝ} {g : GL (Fin n) K} (hg : g ∈ peirce_condition L v h r) : ∀ i, ∀ x ∈ lo L h i, ∀ s, 0 ≤ s →
    OpSubgroupStructure v s x → ∃ y ∈ lo L h i, OpSubgroupStructure v s y ∧ OpSubgroupStructure v (|r| * s) (g.1 *ᵥ x - y) := ((Submonoid.mem_units_iff _ _).1 hg).1.2

end gen

section h_section_46
variable {l : ℕ} [Fact l.Prime]
theorem l_is_nonzero : (l : ℚ_[l]) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : l.Prime).ne_zero
theorem l_at_least_one_weight_decomposition_proximity_2 : (1 : ℝ) ≤ l := by exact_mod_cast (Fact.out : l.Prime).one_lt.le
theorem l_pow_at_least_one (β : ℕ) : (1 : ℝ) ≤ (l : ℝ) ^ β := one_le_pow₀ l_at_least_one_weight_decomposition_proximity_2
end h_section_46

section M_of
variable {n : ℕ} {L : structure_alt_jac n} {l : ℕ} [Fact l.Prime] {c a β : ℕ} {B : Prop} {δ w t : degree_bound_transfer n l}
  (d : bounded_valuation_data L l c a β B δ w t)

theorem ad_of_d_x_eigenvalue : ad L ℚ_[l] d.x = d.e₁ * ad L ℚ_[l] d.x := by
  conv_lhs => rw [← d.cut.2.2.2.1]
  exact ad_of_matrix_vector_product d.cut.1 d.x

theorem kernel_element_in_weight_zero {y : vec_2 n ℚ_[l]} (hy : d.e₁ *ᵥ y = 0) : y ∈ wt L d.x 0 := by
  rw [weight_space_eigenvalue_char]
  have hc : ∀ x, d.e₁ * ad L ℚ_[l] x = ad L ℚ_[l] x * d.e₁ := d.cut.1
  rw [ad_of_d_x_eigenvalue d, hc, ← mulVec_mulVec, hy, mulVec_zero]; simp

theorem commute_x_and_h_prime : ad L ℚ_[l] d.x * ad L ℚ_[l] d.h' = ad L ℚ_[l] d.h' * ad L ℚ_[l] d.x := by
  have h0 : ad L ℚ_[l] d.x *ᵥ d.h' = 0 := by simpa [weight_space_eigenvalue_char] using kernel_element_in_weight_zero d d.cut.2.2.2.2
  have := almost_complex_lattice_automorphic.L.ad_antisymmetry_lie_algebra_adjoint_properties (L := L) d.x d.h'
  rw [h0, almost_complex_lattice_automorphic.L.ad_zero_simultaneous_diagonalization_lie] at this
  exact sub_eq_zero.1 this.symm

theorem h_prime_orthogonal_e1 : ad L ℚ_[l] d.h' * d.e₁ = 0 := by
  have hc : ∀ x, d.e₁ * ad L ℚ_[l] x = ad L ℚ_[l] x * d.e₁ := d.cut.1
  rw [← hc, ← ad_of_matrix_vector_product d.cut.1, d.cut.2.2.2.2, almost_complex_lattice_automorphic.L.ad_zero_simultaneous_diagonalization_lie]

theorem t0_acts_as_scalar_on_weight_i {i : ℤ} {y : vec_2 n ℚ_[l]} (hy : y ∈ wt L d.x i) : d.t₀.1 *ᵥ y = (l : ℚ_[l]) ^ ((a : ℤ) * i) • y :=
  d.tt.2.2 i y hy

theorem t0_inv_acts_as_scalar_on_weight_i {i : ℤ} {y : vec_2 n ℚ_[l]} (hy : y ∈ wt L d.x i) :
    d.t₀⁻¹.1 *ᵥ y = (l : ℚ_[l]) ^ (-((a : ℤ) * i)) • y := by
  have h1 : d.t₀⁻¹.1 *ᵥ (d.t₀.1 *ᵥ y) = y := by rw [mulVec_mulVec, Units.inv_mul, one_mulVec]
  rw [t0_acts_as_scalar_on_weight_i d hy, mulVec_smul] at h1
  conv_rhs => rw [← h1]
  rw [smul_smul, _root_.zpow_neg, inv_mul_cancel₀ (zpow_ne_zero _ l_is_nonzero), one_smul]

theorem commuting_with_x_implies_commutes_t0 {M : sq_matrix n ℚ_[l]} (hM : M * ad L ℚ_[l] d.x = ad L ℚ_[l] d.x * M) :
    Commute d.t₀.1 M ∧ Commute d.t₀⁻¹.1 M := by
  constructor <;> refine matrix_equality_from_weight_agreement d.ty.1.level_c_preservation.2.1 fun i _ y hy => ?_ <;> rw [← mulVec_mulVec, ← mulVec_mulVec]
  · rw [t0_acts_as_scalar_on_weight_i d (commuting_matrix_preserves_weight_space_weight_decomposition_proximity_2 hM hy), t0_acts_as_scalar_on_weight_i d hy, mulVec_smul]
  · rw [t0_inv_acts_as_scalar_on_weight_i d (commuting_matrix_preserves_weight_space_weight_decomposition_proximity_2 hM hy), t0_inv_acts_as_scalar_on_weight_i d hy, mulVec_smul]

theorem t0_fixes_complement_e1 : d.t₀.1 * (1 - d.e₁) = 1 - d.e₁ ∧ d.t₀⁻¹.1 * (1 - d.e₁) = 1 - d.e₁ := by
  have hk : ∀ y, (1 - d.e₁) *ᵥ y ∈ wt L d.x 0 := fun y => kernel_element_in_weight_zero d (by
    rw [mulVec_mulVec, mul_sub, mul_one, d.cut.2.1, sub_self, zero_mulVec])
  constructor <;> refine matrix_mul_vec_ext fun y => ?_ <;> rw [← mulVec_mulVec]
  · rw [t0_acts_as_scalar_on_weight_i d (hk y)]; simp
  · rw [t0_inv_acts_as_scalar_on_weight_i d (hk y)]; simp

end M_of

section h_section_19
variable {n : ℕ} {L : structure_alt_jac n} {l : ℕ} [Fact l.Prime] {c a β : ℕ} {B : Prop} {δ w t : degree_bound_transfer n l}
  (d : bounded_valuation_data L l c a β B δ w t)

variable (L) in
def spectral_decomposition_property_weight_decomposition_proximity (l β shifted_distance_log_sum_bound c : ℕ) [Fact l.Prime] : Prop := ∀ h, bounded_representation_data L c h → OpSubgroupStructure (p_adic_val l) ((l : ℝ) ^ β) h → ∀ S : Set ℤ,
  ∃ π ∈ Algebra.adjoin ℚ {ad L ℚ_[l] h}, lifting_condition_integrality_embedding_bounded (p_adic_val l) (((l : ℝ) ^ β) ^ shifted_distance_log_sum_bound) π ∧
    ∀ i, ∀ y ∈ wt L h i, (i ∈ S → π *ᵥ y = y) ∧ (i ∉ S → π *ᵥ y = (0 : vec_2 n ℚ_[l]))

theorem exists_orthogonal_idempotents_for_x {shifted_distance_log_sum_bound : ℕ} (hg : spectral_decomposition_property_weight_decomposition_proximity L l β shifted_distance_log_sum_bound c) : ∃ π : ℤ → sq_matrix n ℚ_[l], ∀ i,
    π i ∈ Algebra.adjoin ℚ {ad L ℚ_[l] d.x} ∧ lifting_condition_integrality_embedding_bounded (p_adic_val l) (((l : ℝ) ^ β) ^ shifted_distance_log_sum_bound) (π i) ∧
    ∀ j, ∀ y ∈ wt L d.x j, (j = i → π i *ᵥ y = y) ∧ (j ≠ i → π i *ᵥ y = 0) := by
  have hc : n + 2 ≤ c := d.ok.1.1
  have hz : bounded_representation_data L c d.x := condition_monotone_weight_decomposition_proximity d.ty.1.level_c_preservation.2.1 (by omega)
  have hb : OpSubgroupStructure (p_adic_val l) ((l : ℝ) ^ β) d.x := d.extract_witness_from_existential_bounded_field_degree_framework.1 d.x (by simp)
  choose π hπ using fun i : ℤ => hg d.x hz hb {i}
  exact ⟨π, fun i => ⟨(hπ i).1, (hπ i).2.1, fun j y hy =>
    ⟨fun e => ((hπ i).2.2 j y hy).1 (by simp [e]), fun e => ((hπ i).2.2 j y hy).2 (by simpa using e)⟩⟩⟩

theorem decompose_matrix_via_idempotents (π : ℤ → sq_matrix n ℚ_[l]) (hπ : ∀ i j, ∀ y ∈ wt L d.x j, (j = i → π i *ᵥ y = y) ∧ (j ≠ i → π i *ᵥ y = 0))
    (f : ℤ → ℚ_[l]) {M : sq_matrix n ℚ_[l]} (hM : ∀ j, ∀ y ∈ wt L d.x j, M *ᵥ y = f j • y) :
    M = ∑ i ∈ Finset.Icc (-2 : ℤ) 2, f i • π i := by
  refine matrix_equality_from_weight_agreement d.ty.1.level_c_preservation.2.1 fun j hj y hy => ?_
  rw [hM j y hy, Matrix.sum_mulVec, Finset.sum_eq_single j]
  · rw [smul_mulVec, (hπ j j y hy).1 rfl]
  · intro i _ hij; rw [smul_mulVec, (hπ i j y hy).2 (Ne.symm hij), smul_zero]
  · intro hj'; exact absurd (Finset.mem_Icc.2 (by simpa using hj)) hj'

theorem norm_bound_linear_combination_weight_decomposition_proximity {ι : Type} (s : Finset ι) (f : ι → ℚ_[l]) (π : ι → sq_matrix n ℚ_[l]) {R r : ℝ} (hR : 0 ≤ R)
    (hr : 0 ≤ r) (hf : ∀ i ∈ s, ‖f i‖ ≤ R) (hπ : ∀ i ∈ s, lifting_condition_integrality_embedding_bounded (p_adic_val l) r (π i)) :
    lifting_condition_integrality_embedding_bounded (p_adic_val l) (R * r) (∑ i ∈ s, f i • π i) := fun p q => by
  rw [Matrix.sum_apply]
  exact sum_bounded_by s (mul_nonneg hR hr) fun i hi => by
    rw [Matrix.smul_apply, smul_eq_mul]
    exact (map_mul _ _ _).trans_le (mul_le_mul (hf i hi) (hπ i hi p q) ((p_adic_val l).ν.nonneg _) hR)

theorem norm_bound_powers_of_l {i : ℤ} (hi : i ∈ Finset.Icc (-2 : ℤ) 2) (s : ℤ) (hs : s = (a : ℤ) * i ∨ s = -((a : ℤ) * i)) :
    ‖(l : ℚ_[l]) ^ s‖ ≤ ((l : ℝ) ^ a) ^ 2 := by
  rw [Padic.norm_p_zpow, ← pow_mul, ← zpow_natCast]
  apply zpow_le_zpow_right₀ l_at_least_one_weight_decomposition_proximity_2
  have := Finset.mem_Icc.1 hi
  have ha : (0 : ℤ) ≤ a := by positivity
  push_cast
  rcases hs with rfl | rfl <;> nlinarith

theorem norm_bound_t0_and_inverse {shifted_distance_log_sum_bound : ℕ} (hg : spectral_decomposition_property_weight_decomposition_proximity L l β shifted_distance_log_sum_bound c) :
    lifting_condition_integrality_embedding_bounded (p_adic_val l) (((l : ℝ) ^ a) ^ 2 * ((l : ℝ) ^ β) ^ shifted_distance_log_sum_bound) d.t₀.1 ∧
    lifting_condition_integrality_embedding_bounded (p_adic_val l) (((l : ℝ) ^ a) ^ 2 * ((l : ℝ) ^ β) ^ shifted_distance_log_sum_bound) d.t₀⁻¹.1 := by
  obtain ⟨π, hπ⟩ := exists_orthogonal_idempotents_for_x d hg
  have hs := decompose_matrix_via_idempotents d π (fun i j y hy => (hπ i).2.2 j y hy)
  refine ⟨?_, ?_⟩
  · rw [hs (fun i => (l : ℚ_[l]) ^ ((a : ℤ) * i)) (fun j y hy => t0_acts_as_scalar_on_weight_i d hy)]
    exact norm_bound_linear_combination_weight_decomposition_proximity _ _ _ (by positivity) (by positivity) (fun i hi => norm_bound_powers_of_l hi _ (Or.inl rfl))
      (fun i _ => (hπ i).2.1)
  · rw [hs (fun i => (l : ℚ_[l]) ^ (-((a : ℤ) * i))) (fun j y hy => t0_inv_acts_as_scalar_on_weight_i d hy)]
    exact norm_bound_linear_combination_weight_decomposition_proximity _ _ _ (by positivity) (by positivity) (fun i hi => norm_bound_powers_of_l hi _ (Or.inr rfl))
      (fun i _ => (hπ i).2.1)

theorem elements_in_P_satisfy_conditions {C : ℕ} {k : degree_bound_transfer n l} (hk : k ∈ d.P C) : k ∈ bounded_kernel_set L (p_adic_val l) ((l : ℝ) ^ (C * β))⁻¹ ∧ k ∈ monotone_sub {d.e, w.1} ∧
    k ∈ peirce_condition L (p_adic_val l) d.h' ((l : ℝ) ^ (a + C * β))⁻¹ ∧ k ∈ of_lb_and (d.x - d.e *ᵥ d.x) := by
  simp only [bounded_valuation_data.P, Subgroup.mem_inf] at hk
  exact ⟨hk.1.1.1.1, hk.1.1.1.2, hk.2, hk.1.1.2⟩

theorem elements_in_K_prime_satisfy_conditions {κ : degree_bound_transfer n l} (hκ : κ ∈ d.K') :
    κ ∈ bounded_kernel_set L (p_adic_val l) ‖(3 : ℚ_[l])‖ ∧ κ ∈ peirce_condition L (p_adic_val l) d.h' ((l : ℝ) ^ a)⁻¹ := Subgroup.mem_inf.1 hκ

theorem t_in_G_and_fixes_h_prime : t ∈ G L ℚ_[l] ∧ t.1 *ᵥ d.h' = d.h' := by
  have h1 := Subgroup.mem_inf.1 d.tt.1
  have h2 : t ∈ monotone_sub {δ.1} := centralizer_anti_monotone (Set.singleton_subset_iff.2 (Set.mem_insert _ _)) h1.2
  exact ⟨h1.1, (stabilizer_element_fixes_vector (Subgroup.mem_inf.1 ((d.ww.2.2 t h1.1).2.1 h2)).2).1⟩

end h_section_19

section section_scope_3
variable {n : ℕ} {L : structure_alt_jac n} {l : ℕ} [Fact l.Prime] {c a β : ℕ} {B : Prop} {δ w t : degree_bound_transfer n l}
  (d : bounded_valuation_data L l c a β B δ w t)

theorem adjoint_x_times_e_identity : ad L ℚ_[l] d.x * d.e = d.e * ad L ℚ_[l] (d.e *ᵥ d.x) := by
  have h1 := d.ty.1.mem.2.2.2.1
  rw [almost_complex_lattice_automorphic.L.ad_subtractive_simultaneous_diagonalization_lie, sub_mul, sub_eq_zero] at h1
  rw [h1]
  exact (d.ty.1.auxiliary_implication_spectral_bounds_and_nilpotency.2.2 (d.e *ᵥ d.x) (by rw [mulVec_mulVec, d.ty.1.auxiliary_implication_spectral_bounds_and_nilpotency.1])).1

theorem ad_l_mul_v_anihilates_e {z : vec_2 n ℚ_[l]} (hz : ad L ℚ_[l] z * d.e = 0) :
    ad L ℚ_[l] (ad L ℚ_[l] d.x *ᵥ z) * d.e = 0 := by
  rw [almost_complex_lattice_automorphic.L.ad_antisymmetry_lie_algebra_adjoint_properties, sub_mul, mul_assoc, hz, mul_assoc, adjoint_x_times_e_identity d, ← mul_assoc (ad L ℚ_[l] z), hz]; simp

theorem e_mul_v_ad_l_anihilates_kernel {z : vec_2 n ℚ_[l]} (hz : ad L ℚ_[l] z * d.e = 0) : ad L ℚ_[l] (d.e *ᵥ d.x) *ᵥ z = 0 := by
  rw [almost_complex_lattice_automorphic.L.ad_antisymmetric_simultaneous_diagonalization_lie, mulVec_mulVec, hz, zero_mulVec, neg_zero]

theorem adjoin_element_preserves_kernel {p : sq_matrix n ℚ_[l]} (hp : p ∈ Algebra.adjoin ℚ {ad L ℚ_[l] d.x}) :
    ∀ z, ad L ℚ_[l] z * d.e = 0 → ad L ℚ_[l] (p *ᵥ z) * d.e = 0 := by
  induction hp using Algebra.adjoin_induction with
  | mem x hx =>
    rw [Set.mem_singleton_iff] at hx; subst hx
    exact fun z hz => ad_l_mul_v_anihilates_e d hz
  | algebraMap r =>
    intro z hz
    rw [Algebra.algebraMap_eq_smul_one, smul_mulVec, one_mulVec, almost_complex_lattice_automorphic.L.ad_eq_linear_map, LinearMap.map_smul_of_tower,
      ← almost_complex_lattice_automorphic.L.ad_eq_linear_map, smul_mul_assoc, hz, smul_zero]
  | add x y _ _ hx hy =>
    intro z hz; rw [add_mulVec, almost_complex_lattice_automorphic.L.ad_additive_adjoint_structure_constants, add_mul, hx z hz, hy z hz, add_zero]
  | mul x y _ _ hx hy =>
    intro z hz; rw [← mulVec_mulVec]; exact hx _ (hy z hz)

theorem valuation_bound_transfer_weight_decomposition_proximity {shifted_distance_log_sum_bound C : ℕ} (hg : spectral_decomposition_property_weight_decomposition_proximity L l β shifted_distance_log_sum_bound c) {k : degree_bound_transfer n l} (hk : k ∈ d.P C) (y : vec_2 n ℚ_[l])
    (hy : ad L ℚ_[l] y * d.e = 0) (hb : OpSubgroupStructure (p_adic_val l) 1 ((k * t)⁻¹.1 *ᵥ y)) :
    OpSubgroupStructure (p_adic_val l) ((l : ℝ) ^ β) (d.t₀⁻¹.1 *ᵥ y) := by
  obtain ⟨h_ker_finrank_eq, h_second_constraint, -, h_elements⟩ := elements_in_P_satisfy_conditions d hk
  obtain ⟨h_alg_map_mem, from_membership, -⟩ := contraction_group_element_properties h_ker_finrank_eq
  obtain ⟨⟨l_maps_to_zero, h_pair_5⟩, -, -⟩ := group_element_diagonalizable_and_commutes h_alg_map_mem
  have hce := centralizer_of_set_element_commutes h_second_constraint
  have val_transform_under_rational_map : d.e * k.1 = k.1 * d.e := hce.1 _ (by simp)
  have h_commute_10 : d.e * k⁻¹.1 = k⁻¹.1 * d.e := hce.2 _ (by simp)
  have hx1 : k.1 *ᵥ (d.x - d.e *ᵥ d.x) = d.x - d.e *ᵥ d.x := (stabilizer_element_fixes_vector h_elements).1
  have h_set_eq_2 : ∀ z, ad L ℚ_[l] z * d.e = 0 → ad L ℚ_[l] (k.1 *ᵥ z) * d.e = 0 := fun z hz => by
    rw [l_maps_to_zero.ad_linear_expansion (Units.mul_inv k) z, mul_assoc, ← h_commute_10, ← mul_assoc, mul_assoc k.1, hz]; simp
  have h_ad_action_zero : ad L ℚ_[l] (k⁻¹.1 *ᵥ y) * d.e = 0 := by
    rw [h_pair_5.ad_linear_expansion (Units.inv_mul k) y, mul_assoc, ← val_transform_under_rational_map, ← mul_assoc, mul_assoc k⁻¹.1, hy]; simp
  have h_nk_plus_k_bound : ∀ i z, ad L ℚ_[l] z * d.e = 0 → z ∈ wt L d.x i → k.1 *ᵥ z ∈ wt L d.x i := fun i z hz hzi => by
    rw [weight_space_eigenvalue_char] at *
    have hsplit : ad L ℚ_[l] d.x = ad L ℚ_[l] (d.x - d.e *ᵥ d.x) + ad L ℚ_[l] (d.e *ᵥ d.x) := by
      rw [← almost_complex_lattice_automorphic.L.ad_additive_adjoint_structure_constants, sub_add_cancel]
    have hc1 : k.1 * ad L ℚ_[l] (d.x - d.e *ᵥ d.x) = ad L ℚ_[l] (d.x - d.e *ᵥ d.x) * k.1 := by
      rw [l_maps_to_zero, hx1]
    rw [hsplit, add_mulVec, e_mul_v_ad_l_anihilates_kernel d (h_set_eq_2 z hz), add_zero, mulVec_mulVec, ← hc1, ← mulVec_mulVec,
      almost_complex_lattice_automorphic.L.ad_subtractive_simultaneous_diagonalization_lie, sub_mulVec, e_mul_v_ad_l_anihilates_kernel d hz, sub_zero, hzi, mulVec_smul]
  obtain ⟨π, hπ⟩ := exists_orthogonal_idempotents_for_x d hg
  have hs := decompose_matrix_via_idempotents d π (fun i j y hy => (hπ i).2.2 j y hy)
  have h1 : (1 : sq_matrix n ℚ_[l]) = ∑ i ∈ Finset.Icc (-2 : ℤ) 2, (1 : ℚ_[l]) • π i :=
    hs (fun _ => 1) (fun j y _ => by rw [one_mulVec, one_smul])
  have h_val_lt_one_9 : ∀ i z, π i *ᵥ z ∈ wt L d.x i := fun i z => by
    have : ad L ℚ_[l] d.x * π i = (i : ℚ_[l]) • π i := matrix_equality_from_weight_agreement d.ty.1.level_c_preservation.2.1 fun j _ y hy => by
      rw [← mulVec_mulVec, smul_mulVec]
      by_cases hji : j = i
      · subst hji; rw [(hπ j).2.2 j y hy |>.1 rfl]; exact (weight_space_eigenvalue_char.1 hy)
      · rw [((hπ i).2.2 j y hy).2 hji, mulVec_zero, smul_zero]
    rw [weight_space_eigenvalue_char, mulVec_mulVec, this, smul_mulVec]
  have hcomm : ∀ z, ad L ℚ_[l] z * d.e = 0 → d.t₀⁻¹.1 *ᵥ (k.1 *ᵥ z) = k.1 *ᵥ (d.t₀⁻¹.1 *ᵥ z) := fun z hz => by
    have hz' : z = ∑ i ∈ Finset.Icc (-2 : ℤ) 2, π i *ᵥ z := by
      conv_lhs => rw [← one_mulVec z, h1]
      rw [Matrix.sum_mulVec]; simp only [one_smul]
    rw [hz', Matrix.mulVec_sum, Matrix.mulVec_sum, Matrix.mulVec_sum, Matrix.mulVec_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [t0_inv_acts_as_scalar_on_weight_i d (h_nk_plus_k_bound i _ (adjoin_element_preserves_kernel d (hπ i).1 z hz) (h_val_lt_one_9 i z)), t0_inv_acts_as_scalar_on_weight_i d (h_val_lt_one_9 i z), mulVec_smul]
  have hm := d.extract_witness_from_existential_bounded_field_degree_framework.2.2.2.1
  have heq : d.t₀⁻¹.1 *ᵥ (k⁻¹.1 *ᵥ y) = (d.t₀⁻¹ * t).1 *ᵥ ((k * t)⁻¹.1 *ᵥ y) := by
    rw [mulVec_mulVec, mulVec_mulVec, ← Units.val_mul, ← Units.val_mul]
    congr 2; group
  have hy' : y = k.1 *ᵥ (k⁻¹.1 *ᵥ y) := by rw [mulVec_mulVec, Units.mul_inv, one_mulVec]
  rw [hy', hcomm _ h_ad_action_zero, heq]
  have := from_membership.fin_enum_to_poly_ring (hm.fin_enum_to_poly_ring hb (by positivity) zero_le_one) zero_le_one (by positivity)
  simpa using this

end section_scope_3

section section_open_2
variable {n : ℕ} {L : structure_alt_jac n} {l : ℕ} [Fact l.Prime] {c a β : ℕ} {B : Prop} {δ w t : degree_bound_transfer n l}
  (d : bounded_valuation_data L l c a β B δ w t)

theorem norm_sub_closed {r : ℝ} {A B' : sq_matrix n ℚ_[l]} (ha : lifting_condition_integrality_embedding_bounded (p_adic_val l) r A) (hb : lifting_condition_integrality_embedding_bounded (p_adic_val l) r B') : lifting_condition_integrality_embedding_bounded (p_adic_val l) r (A - B') :=
  fun i => vector_norm_bound_sub (ha i) (hb i)

variable (L) in
def approx_decomp (h' y : vec_2 n ℚ_[l]) (s e : ℝ) : Prop := ∃ z ∈ lo L h' 0, OpSubgroupStructure (p_adic_val l) s z ∧ OpSubgroupStructure (p_adic_val l) e (y - z)

theorem approx_decomp_mul_preserves {h' : vec_2 n ℚ_[l]} {g : degree_bound_transfer n l} {r ρ s e : ℝ} {y : vec_2 n ℚ_[l]} (hg : g ∈ peirce_condition L (p_adic_val l) h' r)
    (hg1 : lifting_condition_integrality_embedding_bounded (p_adic_val l) 1 g.1) (hr : |r| ≤ ρ) (hs : 0 ≤ s) (he : ρ * s ≤ e) (h : approx_decomp L h' y s e) :
    approx_decomp L h' (g.1 *ᵥ y) s e := by
  obtain ⟨z, hz, hzs, hyz⟩ := h
  obtain ⟨z', hz', h_z'_property, h_cond⟩ := contraction_approximation_in_low_space hg 0 z hz s hs hzs
  have he0 : 0 ≤ e := le_trans (mul_nonneg ((abs_nonneg r).trans hr) hs) he
  refine ⟨z', hz', h_z'_property, ?_⟩
  have : g.1 *ᵥ y - z' = g.1 *ᵥ (y - z) + (g.1 *ᵥ z - z') := by rw [mulVec_sub]; abel
  rw [this]
  refine OpSubgroupStructure.add ?_ (vector_norm_bound_monotone h_cond ((mul_le_mul_of_nonneg_right hr hs).trans he))
  simpa using hg1.fin_enum_to_poly_ring hyz zero_le_one he0

theorem commuting_matrix_scales_approx {h' : vec_2 n ℚ_[l]} {M : sq_matrix n ℚ_[l]} {b s e : ℝ} {y : vec_2 n ℚ_[l]}
    (hM : M * ad L ℚ_[l] h' = ad L ℚ_[l] h' * M) (hMb : lifting_condition_integrality_embedding_bounded (p_adic_val l) b M) (hb : 0 ≤ b) (hs : 0 ≤ s) (he : 0 ≤ e)
    (h : approx_decomp L h' y s e) : approx_decomp L h' (M *ᵥ y) (b * s) (b * e) := by
  obtain ⟨z, hz, hzs, hyz⟩ := h
  exact ⟨M *ᵥ z, commuting_matrix_preserves_low_space hM 0 hz, hMb.fin_enum_to_poly_ring hzs hb hs, by rw [← mulVec_sub]; exact hMb.fin_enum_to_poly_ring hyz hb he⟩

theorem commutator_valuation_triple {shifted_distance_log_sum_bound C : ℕ} (hg : spectral_decomposition_property_weight_decomposition_proximity L l β shifted_distance_log_sum_bound c) {k k' κ : degree_bound_transfer n l} (hk : k ∈ d.P C) (hk' : k' ∈ d.P C)
    (hκ : κ ∈ d.K') :
    shift_le_out (p_adic_val l) (((l : ℝ) ^ a) ^ 4 * ((l : ℝ) ^ β) ^ (2 * shifted_distance_log_sum_bound + 3)) ((k * t) * κ * (k' * t)⁻¹) ∧
    lifting_condition_integrality_embedding_bounded (p_adic_val l) (((l : ℝ) ^ β) ^ 3) (((k * t) * κ * (k' * t)⁻¹).1 * (1 - d.e₁)) ∧
    ∀ y ∈ lo L d.h' 0, OpSubgroupStructure (p_adic_val l) 1 y → ∃ y' ∈ lo L d.h' 0,
      OpSubgroupStructure (p_adic_val l) (((l : ℝ) ^ β) ^ 3 / (l : ℝ) ^ a) (((k * t) * κ * (k' * t)⁻¹).1 *ᵥ y - y') := by
  set g := (k * t) * κ * (k' * t)⁻¹ with g_def
  have hb1 : (1 : ℝ) ≤ (l : ℝ) ^ β := l_pow_at_least_one β
  have corollary_Q : (0 : ℝ) ≤ (l : ℝ) ^ β := by positivity
  obtain ⟨h_ker_finrank_eq, -, hkp, -⟩ := elements_in_P_satisfy_conditions d hk
  obtain ⟨k_prime_lower, -, h_witness_66, -⟩ := elements_in_P_satisfy_conditions d hk'
  obtain ⟨h_step_result_2, h_field_prop⟩ := elements_in_K_prime_satisfy_conditions d hκ
  obtain ⟨h_alg_map_mem, from_membership, hki⟩ := contraction_group_element_properties h_ker_finrank_eq
  obtain ⟨pg_property, h_k_ge_one, h_contraction_prop⟩ := contraction_group_element_properties k_prime_lower
  obtain ⟨h_le_bound_3, h_kappa_ge_one, inv_nonneg_2⟩ := contraction_group_element_properties h_step_result_2
  obtain ⟨g_le_t, h_log_height_bound_2⟩ := t_in_G_and_fixes_h_prime d
  obtain ⟨⟨h_def_eq_2, h_commutes_2⟩, htc, h_diagonalizable_commutes⟩ := group_element_diagonalizable_and_commutes g_le_t
  have orthogonality_condition := (group_element_diagonalizable_and_commutes h_alg_map_mem).2
  have k_prime_lower_2 := (group_element_diagonalizable_and_commutes pg_property).2
  have h_obtained_15 := (group_element_diagonalizable_and_commutes h_le_bound_3).2
  have ce : ∀ {M : sq_matrix n ℚ_[l]}, (∀ z ∈ exists_commute L ℚ_[l], z * M = M * z) → Commute d.e₁ M := fun h => h _ d.cut.1
  have h_e1_commutes : d.e₁ * ad L ℚ_[l] d.x = ad L ℚ_[l] d.x * d.e₁ := d.cut.1 d.x
  have h_commutes_t0 := commuting_with_x_implies_commutes_t0 d h_e1_commutes
  have m_def_15 : (d.t₀⁻¹ * t).1 = d.t₀⁻¹.1 * t.1 := Units.val_mul _ _
  have h_inv_val_mul : (d.t₀⁻¹ * t)⁻¹.1 = t⁻¹.1 * d.t₀.1 := by rw [_root_.mul_inv_rev, inv_inv, Units.val_mul]
  have ht : t.1 = d.t₀.1 * (d.t₀⁻¹ * t).1 := by rw [← Units.val_mul, mul_inv_cancel_left]
  have hti : t⁻¹.1 = (d.t₀⁻¹ * t)⁻¹.1 * d.t₀⁻¹.1 := by rw [← Units.val_mul]; congr 1; group
  have main_structure_valuation_subgroup_factorization : Commute d.e₁ (d.t₀⁻¹ * t).1 := by rw [m_def_15]; exact h_commutes_t0.2.symm.mul_right (ce htc)
  have commute_e1_inv : Commute d.e₁ (d.t₀⁻¹ * t)⁻¹.1 := by rw [h_inv_val_mul]; exact (ce h_diagonalizable_commutes).mul_right h_commutes_t0.1.symm
  have hm := d.extract_witness_from_existential_bounded_field_degree_framework.2.2.2.1
  have hmi := d.extract_witness_from_existential_bounded_field_degree_framework.2.2.2.2
  have b_eq_max_one := norm_bound_t0_and_inverse d hg
  have product_valuation_bound_relation_valuation_construction : lifting_condition_integrality_embedding_bounded (p_adic_val l) (((l : ℝ) ^ a) ^ 2 * ((l : ℝ) ^ β) ^ shifted_distance_log_sum_bound * (l : ℝ) ^ β) t.1 := by
    rw [ht]; exact b_eq_max_one.1.mul hm (by positivity) corollary_Q
  have h_integrality_embedding : lifting_condition_integrality_embedding_bounded (p_adic_val l) ((l : ℝ) ^ β * (((l : ℝ) ^ a) ^ 2 * ((l : ℝ) ^ β) ^ shifted_distance_log_sum_bound)) t⁻¹.1 := by
    rw [hti]; exact hmi.mul b_eq_max_one.2 corollary_Q (by positivity)
  have hg1 : g.1 = k.1 * t.1 * κ.1 * (t⁻¹.1 * k'⁻¹.1) := by rw [g_def]; simp only [_root_.mul_inv_rev, Units.val_mul]
  have h_destruct_2 : g⁻¹.1 = k'.1 * t.1 * κ⁻¹.1 * (t⁻¹.1 * k⁻¹.1) := by
    rw [g_def]; simp only [_root_.mul_inv_rev, inv_inv, Units.val_mul, mul_assoc]
  have gram_matrix_determinant : ∀ {P Q R S U : sq_matrix n ℚ_[l]} {X Y : ℝ}, 0 ≤ X → 0 ≤ Y → lifting_condition_integrality_embedding_bounded (p_adic_val l) 1 P → lifting_condition_integrality_embedding_bounded (p_adic_val l) X Q →
      lifting_condition_integrality_embedding_bounded (p_adic_val l) 1 R → lifting_condition_integrality_embedding_bounded (p_adic_val l) Y S → lifting_condition_integrality_embedding_bounded (p_adic_val l) 1 U → lifting_condition_integrality_embedding_bounded (p_adic_val l) (X * Y) (P * Q * R * (S * U)) :=
    fun hX hY hP hQ hR hS hU => by
      simpa using ((hP.mul hQ zero_le_one hX).mul hR (mul_nonneg zero_le_one hX) zero_le_one).mul
        (hS.mul hU hY zero_le_one) (mul_nonneg (mul_nonneg zero_le_one hX) zero_le_one) (mul_nonneg hY zero_le_one)
  have hXY : ((l : ℝ) ^ a) ^ 2 * ((l : ℝ) ^ β) ^ shifted_distance_log_sum_bound * (l : ℝ) ^ β * ((l : ℝ) ^ β * (((l : ℝ) ^ a) ^ 2 *
      ((l : ℝ) ^ β) ^ shifted_distance_log_sum_bound)) ≤ ((l : ℝ) ^ a) ^ 4 * ((l : ℝ) ^ β) ^ (2 * shifted_distance_log_sum_bound + 3) := by
    have : ((l : ℝ) ^ a) ^ 2 * ((l : ℝ) ^ β) ^ shifted_distance_log_sum_bound * (l : ℝ) ^ β * ((l : ℝ) ^ β * (((l : ℝ) ^ a) ^ 2 *
      ((l : ℝ) ^ β) ^ shifted_distance_log_sum_bound)) = ((l : ℝ) ^ a) ^ 4 * ((l : ℝ) ^ β) ^ (2 * shifted_distance_log_sum_bound + 2) := by ring
    rw [this]; exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hb1 (by omega)) (by positivity)
  have h_special_derivation : ∀ {M : sq_matrix n ℚ_[l]}, Commute d.e₁ M → Commute (1 - d.e₁) M := fun h => (Commute.one_left _).sub_left h
  have hY : Commute (1 - d.e₁) ((d.t₀⁻¹ * t).1 * κ.1 * (d.t₀⁻¹ * t)⁻¹.1 * k'⁻¹.1) :=
    h_special_derivation (((main_structure_valuation_subgroup_factorization.mul_right (ce h_obtained_15.1)).mul_right commute_e1_inv).mul_right (ce k_prime_lower_2.2))
  have h1 : d.t₀⁻¹.1 * (k'⁻¹.1 * (1 - d.e₁)) = k'⁻¹.1 * (1 - d.e₁) := by
    rw [← (h_special_derivation (ce k_prime_lower_2.2)).eq, ← mul_assoc, (t0_fixes_complement_e1 d).2]
  have hE : g.1 * (1 - d.e₁) = k.1 * ((d.t₀⁻¹ * t).1 * κ.1 * (d.t₀⁻¹ * t)⁻¹.1) * (k'⁻¹.1 * (1 - d.e₁)) := by
    calc _ = k.1 * (d.t₀.1 * (((d.t₀⁻¹ * t).1 * κ.1 * (d.t₀⁻¹ * t)⁻¹.1 * k'⁻¹.1) * (1 - d.e₁))) := by
          rw [hg1, ht, hti]; simp only [mul_assoc]; rw [h1]
      _ = k.1 * (((d.t₀⁻¹ * t).1 * κ.1 * (d.t₀⁻¹ * t)⁻¹.1 * k'⁻¹.1) * (1 - d.e₁)) := by
          rw [← hY.eq, ← mul_assoc d.t₀.1, (t0_fixes_complement_e1 d).1]
      _ = _ := by simp only [mul_assoc]
  have h_sum_elim_comp : lifting_condition_integrality_embedding_bounded (p_adic_val l) ((l : ℝ) ^ β) (1 - d.e₁) := norm_sub_closed (matrix_norm_bound_monotone identity_matrix_degree_zero hb1) d.extract_witness_from_existential_bounded_field_degree_framework.2.2.1
  have h_lift_integrality : lifting_condition_integrality_embedding_bounded (p_adic_val l) ((l : ℝ) ^ β * 1 * (l : ℝ) ^ β) ((d.t₀⁻¹ * t).1 * κ.1 * (d.t₀⁻¹ * t)⁻¹.1) :=
    (hm.mul h_kappa_ge_one corollary_Q zero_le_one).mul hmi (by positivity) corollary_Q
  have frame_elem_in_e : lifting_condition_integrality_embedding_bounded (p_adic_val l) (1 * (l : ℝ) ^ β) (k'⁻¹.1 * (1 - d.e₁)) := h_contraction_prop.mul h_sum_elim_comp zero_le_one corollary_Q
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · rw [hg1]; exact matrix_norm_bound_monotone (gram_matrix_determinant (by positivity) (by positivity) from_membership product_valuation_bound_relation_valuation_construction h_kappa_ge_one h_integrality_embedding h_contraction_prop) hXY
  · rw [h_destruct_2]; exact matrix_norm_bound_monotone (gram_matrix_determinant (by positivity) (by positivity) h_k_ge_one product_valuation_bound_relation_valuation_construction inv_nonneg_2 h_integrality_embedding hki) hXY
  · rw [hE]
    exact matrix_norm_bound_monotone ((from_membership.mul h_lift_integrality zero_le_one (by positivity)).mul frame_elem_in_e (by positivity) (by positivity))
      (le_of_eq (by ring))
  · intro y hy hy1
    have h_last_bound_4 : (0 : ℝ) < l := by exact_mod_cast (Fact.out : l.Prime).pos
    have hr1 : |((l : ℝ) ^ a)⁻¹| ≤ ((l : ℝ) ^ a)⁻¹ := le_of_eq (abs_of_pos (inv_pos.2 (pow_pos h_last_bound_4 _)))
    have norm_inv_two_real_le_one : |((l : ℝ) ^ (a + C * β))⁻¹| ≤ ((l : ℝ) ^ a)⁻¹ := by
      rw [abs_of_pos (inv_pos.2 (pow_pos h_last_bound_4 _))]; exact inv_anti₀ (pow_pos h_last_bound_4 _) (pow_le_pow_right₀ l_at_least_one_weight_decomposition_proximity_2 (by omega))
    have hw0 : ∀ u : vec_2 n ℚ_[l], d.e₁ *ᵥ u ∈ lo L d.h' 0 := fun u =>
      weight_le_implies_lo le_rfl (by rw [weight_space_eigenvalue_char, mulVec_mulVec, h_prime_orthogonal_e1 d, zero_mulVec]; simp)
    have norm_nonneg_z : (1 - d.e₁) *ᵥ y ∈ lo L d.h' 0 := by
      rw [sub_mulVec, one_mulVec]; exact Submodule.sub_mem _ hy (hw0 y)
    have h_growth_params_4 : OpSubgroupStructure (p_adic_val l) ((l : ℝ) ^ β * 1) ((1 - d.e₁) *ᵥ y) := h_sum_elim_comp.fin_enum_to_poly_ring hy1 corollary_Q zero_le_one
    have s0 : approx_decomp L d.h' ((1 - d.e₁) *ᵥ y) ((l : ℝ) ^ β) (((l : ℝ) ^ a)⁻¹ * (l : ℝ) ^ β) :=
      ⟨_, norm_nonneg_z, by simpa using h_growth_params_4, by rw [sub_self]; exact zero_vector_norm_bound (by positivity)⟩
    have e_bound : Commute t.1 (ad L ℚ_[l] d.h') := by show _ = _; rw [h_def_eq_2, h_log_height_bound_2]
    have log_height_from_proj : t⁻¹.1 *ᵥ d.h' = d.h' := by
      conv_lhs => rw [← h_log_height_bound_2]
      rw [mulVec_mulVec, Units.inv_mul, one_mulVec]
    have t_inv_commutes : Commute t⁻¹.1 (ad L ℚ_[l] d.h') := by show _ = _; rw [h_commutes_2, log_height_from_proj]
    have commutes_t0 := commuting_with_x_implies_commutes_t0 d (M := ad L ℚ_[l] d.h') (commute_x_and_h_prime d).symm
    have commute_t0_inv : Commute (d.t₀⁻¹ * t).1 (ad L ℚ_[l] d.h') := by rw [m_def_15]; exact commutes_t0.2.mul_left e_bound
    have commute_t0_inv_2 : Commute (d.t₀⁻¹ * t)⁻¹.1 (ad L ℚ_[l] d.h') := by rw [h_inv_val_mul]; exact t_inv_commutes.mul_left commutes_t0.1
    have s1 := approx_decomp_mul_preserves (Subgroup.inv_mem _ h_witness_66) h_contraction_prop norm_inv_two_real_le_one corollary_Q le_rfl s0
    have s2 := commuting_matrix_scales_approx commute_t0_inv_2.eq hmi corollary_Q corollary_Q (by positivity) s1
    have cancellation_mod_three := approx_decomp_mul_preserves h_field_prop h_kappa_ge_one hr1 (by positivity) (le_of_eq (by ring)) s2
    have existence_bound_nat_param := commuting_matrix_scales_approx commute_t0_inv.eq hm corollary_Q (by positivity) (by positivity) cancellation_mod_three
    have iterated_ack_right_bound := approx_decomp_mul_preserves hkp from_membership norm_inv_two_real_le_one (by positivity) (le_of_eq (by ring)) existence_bound_nat_param
    obtain ⟨z, hz, -, hwz⟩ := iterated_ack_right_bound
    have hw : k.1 *ᵥ ((d.t₀⁻¹ * t).1 *ᵥ (κ.1 *ᵥ ((d.t₀⁻¹ * t)⁻¹.1 *ᵥ (k'⁻¹.1 *ᵥ ((1 - d.e₁) *ᵥ y))))) =
        (g.1 * (1 - d.e₁)) *ᵥ y := by rw [hE]; simp only [mulVec_mulVec, mul_assoc]
    have congruent_mod_n : Commute d.e₁ g.1 := by
      rw [hg1]
      exact (((ce orthogonality_condition.1).mul_right (ce htc)).mul_right (ce h_obtained_15.1)).mul_right ((ce h_diagonalizable_commutes).mul_right (ce k_prime_lower_2.2))
    refine ⟨g.1 *ᵥ (d.e₁ *ᵥ y) + z, Submodule.add_mem _ ?_ hz, ?_⟩
    · rw [mulVec_mulVec, ← congruent_mod_n.eq, ← mulVec_mulVec]; exact hw0 _
    · have : g.1 *ᵥ y - (g.1 *ᵥ (d.e₁ *ᵥ y) + z) = (g.1 * (1 - d.e₁)) *ᵥ y - z := by
        rw [← mulVec_mulVec, sub_mulVec, one_mulVec, mulVec_sub]; abel
      rw [this, ← hw]
      exact vector_norm_bound_monotone hwz (le_of_eq (by ring))

end section_open_2

theorem spectral_projection_implies_morphism_coefficient (hG : axiom_set_for_main_theorem) : step_2_commutator_property := by
  intro c
  obtain ⟨shifted_distance_log_sum_bound, h_obtained_16⟩ := hG c
  refine ⟨0, fun C _ => ⟨2 * shifted_distance_log_sum_bound + 3, fun n L l _ a β B δ w t d => ?_⟩⟩
  have hg : spectral_decomposition_property_weight_decomposition_proximity L l β shifted_distance_log_sum_bound c := h_obtained_16 n L ℚ_[l] (p_adic_val l) _ d.ok.1
  have hb1 : (1 : ℝ) ≤ (l : ℝ) ^ β := l_pow_at_least_one β
  have e1 : (l : ℝ) ^ (4 * a + (2 * shifted_distance_log_sum_bound + 3) * β) = ((l : ℝ) ^ a) ^ 4 * ((l : ℝ) ^ β) ^ (2 * shifted_distance_log_sum_bound + 3) := by
    rw [pow_add, pow_mul', pow_mul']
  have e2 : (l : ℝ) ^ ((2 * shifted_distance_log_sum_bound + 3) * β) = ((l : ℝ) ^ β) ^ (2 * shifted_distance_log_sum_bound + 3) := by rw [pow_mul']
  intro k hk
  refine ⟨fun k' hk' κ hκ => ?_, fun y hy hb => ?_⟩
  · try intro g
    obtain ⟨h1, h2, h3⟩ := commutator_valuation_triple d hg hk hk' hκ
    refine ⟨by rw [e1]; exact h1, by rw [e2]; exact matrix_norm_bound_monotone h2 (pow_le_pow_right₀ hb1 (by omega)),
      fun y hy hy1 => ?_⟩
    obtain ⟨y', hy', h⟩ := h3 y hy hy1
    refine ⟨y', hy', vector_norm_bound_monotone h ?_⟩
    rw [e2]
    exact div_le_div_of_nonneg_right (pow_le_pow_right₀ hb1 (by omega)) (by positivity)
  · rw [e2]; exact vector_norm_bound_monotone (valuation_bound_transfer_weight_decomposition_proximity d hg hk y hy hb) (le_self_pow₀ hb1 (by omega))

end almost_complex_lattice_automorphic.weight_decomposition_proximity
