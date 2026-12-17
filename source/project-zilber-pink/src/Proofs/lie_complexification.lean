import Proofs.vandermonde_matrix_algebra
set_option autoImplicit false
noncomputable section
namespace theta_series_lie_algebra.derivation_eval_structure
open Matrix Complex matrix_quadratic_form_bounds NumberField
open theta_series_lie_algebra.height_bounds_and_theta_series_approximation (vector_field_and_frame_conditions minimal_height_height_bounds_and_theta_series_approximation polynomial_data_structure scaling_factor_existence automorphic_data_structure_automorphic_equivariance_bounds lie_algebra_approximation_property exists_nontrivial_section_with_bound bounded_by_X floor_power_bound_existence descent_with_degree_bound_height_bounds_and_theta_series_approximation quotient_ker_one_minus_sigma_mod_range symmetric_submodule ht p_adic_condition inner_derivation_mod valuation_ring_contraction family_of_points pairwise_comparison_bound flat_instance_indexed_norm_entropy_fiber divisibility_and_valuation_minimization toroidal_decomposition_data algebraic_structure_data_centralizer_adjoin_approximation mod_p_map)
open theta_series_lie_algebra.lie_algebra_height_and_submodule (triangular_group_structure extract_witness_from_existential_bounded_field_degree_framework Ext main_conjugation_result universal_product_expansion_holds prime_ideal_divisibility_tools theta_value_rationality_bound character_exponential_field_bound)
open theta_series_lie_algebra.height_bounds_and_theta_series_approximation.G (matrix_map_K_to_C map_mem_extension linear_map_preserves_extension mem_extension_iff_map mem_extension_implies_mem commutator_preserves_extension lie_subalgebra_of_predicate ad_real_span_closure normalizer_iff_bracket_in_subalgebra indicator_vec imag_det_def pp good_data)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g g₀ g₁ r : ℕ}

section
variable {f : Fin g₀ → Fin g}
theorem lie_complex_extension_criterion {𝔩 : Lie g} {Y : matrix_over g ℂ} : Y ∈ theta_series_lie_algebra.cons_bit 𝔩 ↔ ∀ l : ℂ →ₗ[ℚ] ℚ, Y.map l ∈ 𝔩 := mem_extension_iff_map (U := 𝔩.toSubmodule)
theorem orthogonal_antitone {𝔩 𝔨 : Lie g} (h : 𝔩 ≤ 𝔨) {Y : matrix_over g ℂ} (y : Y ∈ theta_series_lie_algebra.cons_bit 𝔩) : Y ∈ theta_series_lie_algebra.cons_bit 𝔨 := lie_complex_extension_criterion.2 fun l => h (lie_complex_extension_criterion.1 y l)
theorem complexification_of_lie_element {𝔩 : Lie g} {A : matrix_over g ℚ} (h : A ∈ 𝔩) : theta_series_lie_algebra.toC A ∈ theta_series_lie_algebra.cons_bit 𝔩 := Submodule.subset_span ⟨A, h, rfl⟩
theorem linear_map_preserves_complexification_membership {W : Type} [AddCommGroup W] [Module ℂ W] {𝔩 : Lie g} (φ : matrix_over g ℂ →ₗ[ℂ] W) (V : Submodule ℂ W)
    (h : ∀ A ∈ 𝔩, φ (theta_series_lie_algebra.toC A) ∈ V) {Y : matrix_over g ℂ} (y : Y ∈ theta_series_lie_algebra.cons_bit 𝔩) : φ Y ∈ V := linear_map_preserves_extension (U := 𝔩.toSubmodule) φ V h Y y
theorem span_membership_via_generators {A B : Type} [AddCommGroup A] [AddCommGroup B] [Module ℚ A] [Module ℚ B] (φ : A →ₗ[ℚ] B) {s : Set A}
    {V : Submodule ℚ B} (h : ∀ x ∈ s, φ x ∈ V) {a : A} (ha : a ∈ Submodule.span ℚ s) : φ a ∈ V :=
  (Submodule.span_le (p := V.comap φ)).2 h ha
theorem toC_commutes_with_up (A : matrix_over g₀ ℚ) : theta_series_lie_algebra.toC (up f A) = up f (theta_series_lie_algebra.toC A) := up_map_a_eq_up (Rat.castHom ℂ) A
theorem map_commutes_with_up (l : ℂ →ₗ[ℚ] ℚ) (Y : matrix_over g₀ ℂ) : (up f Y).map l = up f (Y.map l) := by
  rw [up, ← vandermonde_map_ring_hom_structure_compatibility_and_submodule_decomposition (Rat.castHom ℂ), ← transpose_map]
  exact (height_bounds_and_theta_series_approximation.G.linear_map_mul_right l _ _).trans (congrArg (· * _) (height_bounds_and_theta_series_approximation.G.linear_map_mul_left l _ _))
theorem mem_lifted_lie_iff_image (hf : Function.Injective f) {𝔩 : Lie g₀} {A : matrix_over g ℚ} : A ∈ pushforward_lie_algebra f 𝔩 ↔ ∃ A₀ ∈ 𝔩, A = up f A₀ :=
  ⟨fun h => (LieSubalgebra.lieSpan_le (K := lie_subalgebra_of_predicate (fun A => ∃ A₀ ∈ 𝔩, A = up f A₀) ⟨0, zero_mem _, scale_zero_id.symm⟩
    (by rintro _ _ ⟨a, x, rfl⟩ ⟨b, y, rfl⟩; exact ⟨_, add_mem x y, (update_add_decomposition a b).symm⟩)
    (by rintro c _ ⟨a, x, rfl⟩; exact ⟨_, 𝔩.smul_mem c x, (up_smul c a).symm⟩)
    (by rintro _ _ ⟨a, x, rfl⟩ ⟨b, y, rfl⟩; exact ⟨_, ad_real_span_closure x y, by rw [up_mul_of_injective hf, up_mul_of_injective hf, up_sub]⟩))).2
    (by rintro _ ⟨a, x, rfl⟩; exact ⟨a, x, rfl⟩) h, fun ⟨a, x, e⟩ => LieSubalgebra.subset_lieSpan ⟨a, x, e.symm⟩⟩
theorem mem_complexification_lifted_iff_image (hf : Function.Injective f) {𝔩 : Lie g₀} {Y : matrix_over g ℂ} :
    Y ∈ theta_series_lie_algebra.cons_bit (pushforward_lie_algebra f 𝔩) ↔ ∃ Y₀ ∈ theta_series_lie_algebra.cons_bit 𝔩, Y = up f Y₀ := by
  refine ⟨fun h => ?_, fun ⟨a, x, e⟩ => lie_complex_extension_criterion.2 fun l => (mem_lifted_lie_iff_image hf).2 ⟨_, lie_complex_extension_criterion.1 x l, by rw [e, map_commutes_with_up]⟩⟩
  obtain ⟨a, x, e⟩ := linear_map_preserves_complexification_membership .id ((theta_series_lie_algebra.cons_bit 𝔩).map (up_linear_map ℂ f)) (fun A hA => by
    obtain ⟨a, x, rfl⟩ := (mem_lifted_lie_iff_image hf).1 hA
    exact ⟨_, complexification_of_lie_element x, (toC_commutes_with_up a).symm⟩) h
  exact ⟨a, x, e.symm⟩
theorem slice_dimension_bound_from_span : ultrafilter_limit_structure_probabilistic_independence_bounds_3 := fun g₀ g r f hf => ⟨ih_preserves_injective hf, fun R _ => ⟨vandermonde_transpose_mul_self_eq_one hf, vandermonde_commutes_with_J f, fun j => by
    ext a; simp [low, core_morphism_map, ih, one_apply, Pi.single_apply]⟩, fun R _ => up_induction_compat f,
  fun _ => ⟨fun _ => mem_lifted_lie_iff_image hf, fun _ => mem_complexification_lifted_iff_image hf⟩⟩

variable {𝔞 𝔫 : Lie g} (h : ∀ a ∈ 𝔞, ∀ n ∈ 𝔫, a * n - n * a ∈ 𝔫)
include h
theorem sub_sup_mem_iff {A : matrix_over g ℚ} : A ∈ 𝔞 ⊔ 𝔫 ↔ ∃ a ∈ 𝔞, A - a ∈ 𝔫 :=
  ⟨fun x => (sup_le (c := lie_subalgebra_of_predicate (fun A => ∃ a ∈ 𝔞, A - a ∈ 𝔫) ⟨0, zero_mem _, by simp⟩
    (fun _ _ ⟨a, x, y⟩ ⟨b, z, w⟩ => ⟨_, add_mem x z, by convert add_mem y w using 1; abel⟩)
    (fun c _ ⟨a, x, y⟩ => ⟨_, 𝔞.smul_mem c x, by rw [← smul_sub]; exact 𝔫.smul_mem c y⟩)
    fun _ _ ⟨a, x, y⟩ ⟨b, z, w⟩ => ⟨_, ad_real_span_closure x z, by
      convert add_mem (sub_mem (h a x _ w) (h b z _ y)) (ad_real_span_closure y w) using 1; noncomm_ring⟩)
    (fun a x => ⟨a, x, by simp⟩) fun n y => ⟨0, zero_mem _, by simpa using y⟩) x,
    fun ⟨a, x, y⟩ => by simpa using add_mem (le_sup_left (b := 𝔫) x) (le_sup_right (a := 𝔞) y)⟩
theorem span_sup_distributive {Y : matrix_over g ℂ} : Y ∈ theta_series_lie_algebra.cons_bit (𝔞 ⊔ 𝔫) ↔ ∃ a ∈ theta_series_lie_algebra.cons_bit 𝔞, Y - a ∈ theta_series_lie_algebra.cons_bit 𝔫 := by
  refine ⟨fun x => ?_, fun ⟨a, x, y⟩ => by simpa using add_mem (orthogonal_antitone le_sup_left x) (orthogonal_antitone le_sup_right y)⟩
  obtain ⟨a, x, n, y, e⟩ := Submodule.mem_sup.1 (linear_map_preserves_complexification_membership .id (theta_series_lie_algebra.cons_bit 𝔞 ⊔ theta_series_lie_algebra.cons_bit 𝔫) (fun A hA => by
    obtain ⟨a, x, y⟩ := (sub_sup_mem_iff h).1 hA
    exact Submodule.mem_sup.2 ⟨_, complexification_of_lie_element x, _, complexification_of_lie_element y, (height_bounds_and_theta_series_approximation.G.map_add_matrix _ _).symm.trans (by simp [theta_series_lie_algebra.toC])⟩) x)
  exact ⟨a, x, by rw [← show a + n = Y from e]; simpa using y⟩
end

section
variable {R : Type} [CommRing R] {f : Fin g₀ → Fin g} (hf : Function.Injective f)
def block_embed (f : Fin g₀ → Fin g) (A : matrix_over g₀ R) : matrix_over g R := up f A + (1 - up f 1)
theorem block_embed_one : block_embed f (1 : matrix_over g₀ R) = 1 := by simp [block_embed]
theorem block_embed_map_commutes {S : Type} [CommRing S] (φ : R →+* S) (A : matrix_over g₀ R) : (block_embed f A).map φ = block_embed f (A.map φ) := by
  change φ.mapMatrix _ = _
  rw [block_embed, map_add, map_sub, map_one]
  exact congrArg₂ _ (up_map_a_eq_up φ A) (congrArg _ ((up_map_a_eq_up φ 1).trans (congrArg _ (map_one φ.mapMatrix))))
include hf
theorem block_embed_mul_right (A B : matrix_over g₀ R) : block_embed f A * up f B = up f (A * B) := by simp [block_embed, add_mul, sub_mul, up_mul_of_injective hf]
theorem block_embed_mul_left (A B : matrix_over g₀ R) : up f A * block_embed f B = up f (A * B) := by simp [block_embed, mul_add, mul_sub, up_mul_of_injective hf]
theorem block_embed_mul (A B : matrix_over g₀ R) : block_embed f A * block_embed f B = block_embed f (A * B) := by
  rw [block_embed, add_mul, sub_mul, block_embed_mul_left hf, block_embed_mul_left hf]; simp [block_embed]
theorem involution_on_span {A : matrix_over g₀ R} (h : A ∈ symplecticGroup (Fin g₀) R) : block_embed f A ∈ symplecticGroup (Fin g) R := by
  rw [SymplecticGroup.mem_iff'] at h ⊢
  have e : (block_embed f A)ᵀ * J (Fin g) R = up f (Aᵀ * J (Fin g₀) R) + (J (Fin g) R - up f (J (Fin g₀) R)) := by
    simp [block_embed, choice_T_tau_plus_16, add_mul, sub_mul, up_mul_commute_right (vandermonde_transpose_commutes_with_J f)]
  rw [e, add_mul, sub_mul, block_embed_mul_left hf, block_embed_mul_left hf, h, block_embed, mul_add, mul_sub, scalar_mul_commutes_with_lift (vandermonde_commutes_with_J f), scalar_mul_commutes_with_lift (vandermonde_commutes_with_J f)]
  simp
theorem up_preserves_pure_tensor : up (ih r f) (pp g₀ r R) = pp g r R := by
  have a : up (ih r f) (imag_det_def g₀ r R + pp g₀ r R) = imag_det_def g r R + pp g r R := by rw [plus_pp_eq_up_natAdd, plus_pp_eq_up_natAdd, up_lift_composition_lemma, ih_compat_nat_add]
  rwa [update_add_decomposition, up_induction_base hf, add_right_inj] at a
variable {n : matrix_over (g + r) R} {A : matrix_over (g₀ + r) R} {c : R} (k : good_data 0 n)
include k
theorem up_action_on_eigenvector_left (o : (core_morphism_map R (Fin.castAdd r ∘ f))ᵀ * n = 0) (hA : A * imag_det_def g₀ r R = c • imag_det_def g₀ r R) :
    up (ih r f) A * n = c • (imag_det_def g r R * n) := by
  have e : up (ih r f) 1 * n = imag_det_def g r R * n := by
    rw [of_special_T, add_mul, add_mul, k.p, up, Matrix.mul_assoc, o]; simp
  rw [← mul_one A, ← up_mul_of_injective (ih_preserves_injective hf), mul_assoc, e, ← mul_assoc, up_rational_id (ih_is_good_embedding hf), hA, up_smul, up_induction_base hf, smul_mul_assoc]
theorem up_action_on_eigenvector_right (o : n * core_morphism_map R (Fin.castAdd r ∘ f) = 0) (hA : pp g₀ r R * A = c • pp g₀ r R) :
    n * up (ih r f) A = c • (n * pp g r R) := by
  have e : n * up (ih r f) 1 = n * pp g r R := by
    rw [of_special_T, mul_add, mul_add, k.2, up, ← Matrix.mul_assoc, ← Matrix.mul_assoc, o]; simp
  rw [← one_mul A, ← up_mul_of_injective (ih_preserves_injective hf), ← mul_assoc, e, mul_assoc, pp_up_intertwine (ih_is_good_embedding hf), hA, up_smul, up_preserves_pure_tensor hf, mul_smul_comm]
end

def nilpotent_triple_condition (f : Fin g₀ → Fin g) (𝔫 : Lie (g + r)) : Prop := ∀ n ∈ 𝔫, good_data 0 n ∧ imag_det_def g r ℚ * n + n * pp g r ℚ ∈ 𝔫 ∧
  (core_morphism_map ℚ (Fin.castAdd r ∘ f))ᵀ * n = 0 ∧ n * core_morphism_map ℚ (Fin.castAdd r ∘ f) = 0

section
variable {f : Fin g₀ → Fin g} (hf : Function.Injective f) {𝔫 exponential_size_witness : Lie (g + r)}
include hf
theorem nilpotent_Y_from_commutator (h : nilpotent_triple_condition f 𝔫) {𝔞 : Lie (g₀ + r)} (ha : ∀ A ∈ 𝔞, is_block_upper_triangular A) :
    ∀ a ∈ pushforward_lie_algebra (ih r f) 𝔞, ∀ n ∈ 𝔫, a * n - n * a ∈ 𝔫 := fun a x n y => by
  obtain ⟨A, hA, rfl⟩ := (mem_lifted_lie_iff_image (ih_preserves_injective hf)).1 x
  obtain ⟨c, k⟩ := height_bounds_and_theta_series_approximation.G.iff_decomposition.1 (ha A hA)
  obtain ⟨h1, h2, h3, h4⟩ := h n y
  rw [up_action_on_eigenvector_left hf h1 h3 k.2, up_action_on_eigenvector_right hf h1 h4 (k.p.trans (neg_smul _ _).symm), neg_smul, sub_neg_eq_add, ← smul_add]
  exact 𝔫.smul_mem c h2
theorem nilpotency_preserved_under_embedding {𝔩 : Lie g₀} {N : ℕ} (h : bounded_rational_submodule 𝔩.toSubmodule N) : bounded_rational_submodule (pushforward_lie_algebra f 𝔩).toSubmodule N := fun A hA => by
  obtain ⟨a, x, rfl⟩ := (mem_lifted_lie_iff_image hf).1 hA
  change up_linear_map ℚ f a ∈ _
  refine span_membership_via_generators _ ?_ (h x)
  rintro _ ⟨y, B, b, rfl⟩
  exact Submodule.subset_span ⟨(mem_lifted_lie_iff_image hf).2 ⟨_, y, rfl⟩, up f B, up_integer_matrix_bound hf b, up_map_a_eq_up (Int.castRingHom ℚ) B⟩
theorem F_S_inverse (h : nilpotent_triple_condition f 𝔫) {𝔞 : Lie (g₀ + r)} (ha : ∀ A ∈ 𝔞, is_block_upper_triangular A) {N : ℕ} (s : spectral_gap_data 𝔞 N) (s' : bounded_rational_submodule 𝔫.toSubmodule N) :
    ∃ 𝔮 : Lie (g + r), (∀ A ∈ 𝔮, is_block_upper_triangular A) ∧ spectral_gap_data 𝔮 N ∧ ∀ Y, Y ∈ theta_series_lie_algebra.cons_bit 𝔮 ↔ ∃ A ∈ theta_series_lie_algebra.cons_bit 𝔞, Y - up (ih r f) A ∈ theta_series_lie_algebra.cons_bit 𝔫 := by
  have b := nilpotent_Y_from_commutator hf h ha
  have hi := ih_preserves_injective (r := r) hf
  refine ⟨pushforward_lie_algebra (ih r f) 𝔞 ⊔ 𝔫, fun A hA => ?_, ?_, fun Y => (span_sup_distributive b).trans ⟨fun ⟨a, x, y⟩ => ?_,
    fun ⟨a, x, y⟩ => ⟨_, (mem_complexification_lifted_iff_image hi).2 ⟨a, x, rfl⟩, y⟩⟩⟩
  · obtain ⟨_, x', y⟩ := (sub_sup_mem_iff b).1 hA
    obtain ⟨a, x, rfl⟩ := (mem_lifted_lie_iff_image hi).1 x'
    obtain ⟨c, k⟩ := height_bounds_and_theta_series_approximation.G.iff_decomposition.1 (ha a x)
    exact height_bounds_and_theta_series_approximation.G.iff_decomposition.2 ⟨_, by simpa using (up_induction_preserves_isDiag hf k).add (h _ y).1⟩
  · obtain ⟨δ, hδ, s⟩ := s
    have inv : (⟨block_embed (ih r f) δ.1, involution_on_span hi δ.2⟩ : multiplicative_submultiplicative (g + r))⁻¹ = ⟨block_embed (ih r f) δ⁻¹.1, involution_on_span hi δ⁻¹.2⟩ :=
      inv_eq_of_mul_eq_one_right (Subtype.ext ((block_embed_mul hi _ _).trans
        ((congrArg _ (congrArg Subtype.val (mul_inv_cancel δ))).trans block_embed_one)))
    have diagonal_torus_element_root_group_frobenius : ∀ A : matrix_over (g₀ + r) ℤ, omega_is_good (block_embed (ih r f) A) = block_embed (ih r f) (omega_is_good A) := block_embed_map_commutes (Int.castRingHom ℚ)
    refine ⟨⟨block_embed (ih r f) δ.1, involution_on_span hi δ.2⟩, height_bounds_and_theta_series_approximation.G.unit_iff_mul.2 ?_, fun A hA => ?_⟩
    · rw [← up_induction_base hf]; exact (block_embed_mul_right hi _ _).trans (congrArg _ (height_bounds_and_theta_series_approximation.G.unit_iff_mul.1 hδ))
    simp only [inv, diagonal_torus_element_root_group_frobenius]
    obtain ⟨_, x', y⟩ := (sub_sup_mem_iff b).1 hA
    obtain ⟨a, x, rfl⟩ := (mem_lifted_lie_iff_image hi).1 x'
    rw [← add_sub_cancel (up_linear_map ℚ (ih r f) a) A]
    refine add_mem (span_membership_via_generators _ ?_ (s x)) (Submodule.span_mono ?_ (s' y))
    · rintro a ⟨x, B, b, e⟩
      refine Submodule.subset_span ⟨le_sup_left (b := 𝔫) ((mem_lifted_lie_iff_image hi).2 ⟨_, x, rfl⟩), up _ B, up_integer_matrix_bound hi b, ?_⟩
      exact (up_map_a_eq_up (Int.castRingHom ℚ) B).trans ((congrArg _ e).trans (by rw [← block_embed_mul_left hi, ← block_embed_mul_right hi]; rfl))
    · rintro n ⟨y, B, b, e⟩
      obtain ⟨h1, -, h3, h4⟩ := h n y
      refine ⟨le_sup_right (a := pushforward_lie_algebra (ih r f) 𝔞) y, B, b, e.trans ?_⟩
      have l : block_embed (ih r f) (omega_is_good δ.1) * n = n := by
        rw [block_embed, add_mul, sub_mul, up_action_on_eigenvector_left (A := omega_is_good δ.1) hf h1 h3 ((height_bounds_and_theta_series_approximation.G.unit_mul_R hδ).trans (one_smul _ _).symm),
          up_action_on_eigenvector_left hf h1 h3 ((one_mul _).trans (one_smul _ _).symm)]
        simp
      rw [l, block_embed, mul_add, mul_sub, up_action_on_eigenvector_right (A := omega_is_good δ⁻¹.1) hf h1 h4 ((height_bounds_and_theta_series_approximation.G.unit_mul_pp (height_bounds_and_theta_series_approximation.G.units_inv hδ)).trans (one_smul _ _).symm),
        up_action_on_eigenvector_right hf h1 h4 ((mul_one _).trans (one_smul _ _).symm)]
      simp
  · obtain ⟨a', x', rfl⟩ := (mem_complexification_lifted_iff_image hi).1 x
    exact ⟨a', x', y⟩
end

def factorial_R_le_F_R (f : Fin g₀ → Fin g) : Fin (g₀ + g₀) → Fin (g + g) :=
  Fin.addCases (fun i => Fin.castAdd g (f i)) fun i => Fin.natAdd g (f i)
theorem injective_map_preserves_injectivity_structure_compatibility_and_submodule_decomposition {f : Fin g₀ → Fin g} (hf : Function.Injective f) : Function.Injective (factorial_R_le_F_R f) := fun a b e => by
  induction a using Fin.addCases <;> induction b using Fin.addCases <;> simp [factorial_R_le_F_R, Fin.ext_iff, -Fin.natAdd_eq_addNat] at e ⊢
  · exact congrArg _ (hf (Fin.ext e))
  · rename_i i j; have := (f i).2; omega
  · rename_i i j; have := (f j).2; omega
  · exact congrArg _ (hf (Fin.ext e))
theorem commutation_of_induced_map_and_embedding (f : Fin g₀ → Fin g) (b : Bool) :
    ih (r + r) (factorial_R_le_F_R f) ∘ height_bounds_and_theta_series_approximation.fintype_index (g := g₀) (r := r) b = height_bounds_and_theta_series_approximation.fintype_index b ∘ ih r f := funext fun i => by
  cases b <;> induction i using Fin.addCases <;> simp [ih, factorial_R_le_F_R, height_bounds_and_theta_series_approximation.fintype_index, box_add_rearrangement, -Fin.natAdd_eq_addNat]
theorem up_commutes_with_pair_construction {R : Type} [CommRing R] (f : Fin g₀ → Fin g) (A B : matrix_over (g₀ + r) R) :
    up (ih (r + r) (factorial_R_le_F_R f)) (map_finset_sum_matrix A B) = map_finset_sum_matrix (up (ih r f) A) (up (ih r f) B) := by
  simp only [eq_up_add, update_add_decomposition, up_lift_composition_lemma, commutation_of_induced_map_and_embedding]
theorem pair_construction_injective_structure_compatibility_and_submodule_decomposition {R : Type} [CommRing R] {A B A' B' : matrix_over (g + r) R} (e : map_finset_sum_matrix A B = map_finset_sum_matrix A' B') : A = A' ∧ B = B' := by
  have := fromBlocks_inj.1 ((reindex _ _).injective e)
  exact ⟨this.1, this.2.2.2⟩
theorem vanishing_on_components_implies_vanishing {G : ℕ} {F : Fin (g₀ + g₁) → Fin G} {X : matrix_over G ℚ} (a : X * core_morphism_map ℚ (F ∘ Fin.castAdd g₁) = 0)
    (b : X * core_morphism_map ℚ (F ∘ Fin.natAdd g₀) = 0) : X * core_morphism_map ℚ F = 0 := by
  rw [← vandermonde_mul_comp, ← Matrix.mul_assoc] at a b
  rw [← Matrix.mul_one (X * _), ← up_one_add_up_one_eq_one g₀ g₁]
  simp [up, Matrix.mul_add, ← Matrix.mul_assoc, a, b]
theorem relation_preserved_under_embedding_structure_compatibility_and_submodule_decomposition {f : Fin g₀ → Fin g} {𝔫 : Lie (g + r)} (h : nilpotent_triple_condition f 𝔫) (b : Bool) :
    nilpotent_triple_condition (r := r + r) (factorial_R_le_F_R f) (pushforward_lie_algebra (height_bounds_and_theta_series_approximation.fintype_index b) 𝔫) := fun a x => by
  obtain ⟨n, y, rfl⟩ := (mem_lifted_lie_iff_image (bool_map_injective b)).1 x
  obtain ⟨h1, h2, h3, h4⟩ := h n y
  have key : ∀ n : matrix_over (g + r) ℚ, n * core_morphism_map ℚ (Fin.castAdd r ∘ f) = 0 →
      up (height_bounds_and_theta_series_approximation.fintype_index b) n * core_morphism_map ℚ (Fin.castAdd (r + r) ∘ factorial_R_le_F_R f) = 0 := fun n e => by
    have e1 : (Fin.castAdd (r + r) ∘ factorial_R_le_F_R f) ∘ Fin.castAdd g₀ = height_bounds_and_theta_series_approximation.fintype_index false ∘ Fin.castAdd r ∘ f :=
      funext fun i => by simp [factorial_R_le_F_R, height_bounds_and_theta_series_approximation.fintype_index, box_add_rearrangement, -Fin.natAdd_eq_addNat]
    have e2 : (Fin.castAdd (r + r) ∘ factorial_R_le_F_R f) ∘ Fin.natAdd g₀ = height_bounds_and_theta_series_approximation.fintype_index true ∘ Fin.castAdd r ∘ f :=
      funext fun i => by simp [factorial_R_le_F_R, height_bounds_and_theta_series_approximation.fintype_index, box_add_rearrangement, -Fin.natAdd_eq_addNat]
    have z : ∀ b', up (height_bounds_and_theta_series_approximation.fintype_index b) n * core_morphism_map ℚ (height_bounds_and_theta_series_approximation.fintype_index b' ∘ Fin.castAdd r ∘ f) = 0 := fun b' => by
      rw [← vandermonde_mul_comp, up, Matrix.mul_assoc, ← Matrix.mul_assoc (core_morphism_map ℚ _)ᵀ]
      cases b <;> cases b' <;>
        simp [vandermonde_transpose_mul_self_eq_one (bool_map_injective _), vandermonde_transpose_mul_disjoint_eq_zero bool_maps_disjoint_range, vandermonde_transpose_mul_disjoint_eq_zero fun x y => (bool_maps_disjoint_range y x).symm, Matrix.mul_assoc, e]
    exact vanishing_on_components_implies_vanishing (e1 ▸ z false) (e2 ▸ z true)
  refine ⟨⟨preserves_property_up h1.1, by rw [up_rational_id (bool_map_is_good_embedding b), h1.2, zero_smul, zero_smul, scale_zero_id]⟩, (mem_lifted_lie_iff_image (bool_map_injective b)).2 ⟨_, h2, by
    rw [up_intertwine (bool_map_is_good_embedding b), up_pp_intertwine_right (bool_map_is_good_embedding b), update_add_decomposition]⟩, ?_, key n h4⟩
  simpa [choice_T_tau_plus_16] using congrArg transpose (key nᵀ (by simpa using congrArg transpose h3))

theorem existence_of_lifted_lie_algebra {f : Fin g₀ → Fin g} (hf : Function.Injective f) {𝔫 exponential_size_witness : Lie (g + r)} (h : nilpotent_triple_condition f 𝔫) (h' : nilpotent_triple_condition f exponential_size_witness)
    {𝔞 : Lie ((g₀ + g₀) + (r + r))} (ha : ∀ A ∈ 𝔞, is_block_upper_triangular A) {N : ℕ} (s : spectral_gap_data 𝔞 N) (t : bounded_rational_submodule 𝔫.toSubmodule N)
    (t' : bounded_rational_submodule exponential_size_witness.toSubmodule N) : ∃ 𝔮 : Lie ((g + g) + (r + r)), (∀ A ∈ 𝔮, is_block_upper_triangular A) ∧ spectral_gap_data 𝔮 N ∧
      ∀ Y' Y : matrix_over (g + r) ℂ, map_finset_sum_matrix Y' Y ∈ theta_series_lie_algebra.cons_bit 𝔮 ↔ ∃ A' A : matrix_over (g₀ + r) ℂ, map_finset_sum_matrix A' A ∈ theta_series_lie_algebra.cons_bit 𝔞 ∧
        Y' - up (ih r f) A' ∈ theta_series_lie_algebra.cons_bit exponential_size_witness ∧ Y - up (ih r f) A ∈ theta_series_lie_algebra.cons_bit 𝔫 := by
  have b : ∀ a ∈ pushforward_lie_algebra (height_bounds_and_theta_series_approximation.fintype_index false) exponential_size_witness, ∀ n ∈ pushforward_lie_algebra (height_bounds_and_theta_series_approximation.fintype_index true) 𝔫, a * n - n * a ∈ pushforward_lie_algebra (height_bounds_and_theta_series_approximation.fintype_index true) 𝔫 := fun a x n y => by
    obtain ⟨a, -, rfl⟩ := (mem_lifted_lie_iff_image (bool_map_injective _)).1 x
    obtain ⟨n, -, rfl⟩ := (mem_lifted_lie_iff_image (bool_map_injective _)).1 y
    rw [up_mul_disjoint_eq_zero bool_maps_disjoint_range, up_mul_disjoint_eq_zero fun x y => (bool_maps_disjoint_range y x).symm, sub_self]
    exact zero_mem _
  obtain ⟨𝔮, p, z, e⟩ := F_S_inverse (r := r + r) (𝔫 := pushforward_lie_algebra (height_bounds_and_theta_series_approximation.fintype_index false) exponential_size_witness ⊔ pushforward_lie_algebra (height_bounds_and_theta_series_approximation.fintype_index true) 𝔫) (injective_map_preserves_injectivity_structure_compatibility_and_submodule_decomposition hf) (fun n y => by
    obtain ⟨a, x, y⟩ := (sub_sup_mem_iff b).1 y
    obtain ⟨a1, a2, a3, a_le_t_minus_invR_times_J_with_Q⟩ := relation_preserved_under_embedding_structure_compatibility_and_submodule_decomposition h' false a x
    obtain ⟨bound_iterated, k_leq_R_bound, card_le_two_pow_T, block_matrix_assembly⟩ := relation_preserved_under_embedding_structure_compatibility_and_submodule_decomposition h true _ y
    rw [← add_sub_cancel a n]
    exact ⟨by simpa using a1.add bound_iterated, (sub_sup_mem_iff b).2 ⟨_, a2, by convert k_leq_R_bound using 1; noncomm_ring⟩,
      by rw [Matrix.mul_add, a3, card_le_two_pow_T, add_zero], by rw [Matrix.add_mul, a_le_t_minus_invR_times_J_with_Q, block_matrix_assembly, add_zero]⟩) ha s (fun n y => by
    obtain ⟨a, x, y⟩ := (sub_sup_mem_iff b).1 y
    rw [← add_sub_cancel a n]
    refine add_mem (Submodule.span_mono ?_ (nilpotency_preserved_under_embedding (bool_map_injective _) t' x)) (Submodule.span_mono ?_ (nilpotency_preserved_under_embedding (bool_map_injective _) t y))
    · exact fun _ w => ⟨le_sup_left (b := pushforward_lie_algebra (height_bounds_and_theta_series_approximation.fintype_index true) 𝔫) w.1, w.2⟩
    · exact fun _ w => ⟨le_sup_right (a := pushforward_lie_algebra (height_bounds_and_theta_series_approximation.fintype_index false) exponential_size_witness) w.1, w.2⟩)
  refine ⟨𝔮, p, z, fun Y' Y => (e _).trans ⟨fun ⟨A, x, y⟩ => ?_, fun ⟨A', A, x, y', y⟩ => ⟨_, x, (span_sup_distributive b).2
    ⟨_, (mem_complexification_lifted_iff_image (bool_map_injective _)).2 ⟨_, y', rfl⟩, (mem_complexification_lifted_iff_image (bool_map_injective _)).2 ⟨_, y, by
      simp only [up_commutes_with_pair_construction]; simp only [eq_up_add, up_sub]; abel⟩⟩⟩⟩⟩
  obtain ⟨a, one_le_y_x, y2⟩ := (span_sup_distributive b).1 y
  obtain ⟨n', y', rfl⟩ := (mem_complexification_lifted_iff_image (bool_map_injective _)).1 one_le_y_x
  obtain ⟨n, y, w⟩ := (mem_complexification_lifted_iff_image (bool_map_injective _)).1 y2
  have hi := ih_preserves_injective (r := r + r) (injective_map_preserves_injectivity_structure_compatibility_and_submodule_decomposition hf)
  have w_of_EE_identity : up (ih (r + r) (factorial_R_le_F_R f)) A = map_finset_sum_matrix (Y' - n') (Y - n) := by
    simp only [eq_up_add, up_sub] at w ⊢; rw [← w]; abel
  have o : up (ih (r + r) (factorial_R_le_F_R f)) (1 : matrix_over _ ℂ) = map_finset_sum_matrix (up (ih r f) 1) (up (ih r f) 1) := by
    rw [← up_commutes_with_pair_construction, map_finset_sum_matrix, fromBlocks_one]; exact congrArg _ (submatrix_one_equiv _).symm
  have w_of_WEx_identity : up (ih (r + r) (factorial_R_le_F_R f)) A = map_finset_sum_matrix (up (ih r f) ((core_morphism_map ℂ (ih r f))ᵀ * (Y' - n') * core_morphism_map ℂ (ih r f)))
      (up (ih r f) ((core_morphism_map ℂ (ih r f))ᵀ * (Y - n) * core_morphism_map ℂ (ih r f))) := by
    rw [← one_mul A, ← mul_one (1 * A), ← up_mul_of_injective hi, ← up_mul_of_injective hi, w_of_EE_identity, o]
    simp only [eq_up_add, add_mul, mul_add, up_mul_of_injective (bool_map_injective _), up_mul_disjoint_eq_zero bool_maps_disjoint_range, up_mul_disjoint_eq_zero fun x y => (bool_maps_disjoint_range y x).symm,
      add_zero, zero_add]
    simp only [up, Matrix.mul_one, Matrix.mul_assoc]
  obtain ⟨u', u⟩ := pair_construction_injective_structure_compatibility_and_submodule_decomposition (w_of_EE_identity.symm.trans w_of_WEx_identity)
  rw [← up_commutes_with_pair_construction] at w_of_WEx_identity
  exact ⟨_, _, matrix_int_to_rat_injective hi w_of_WEx_identity ▸ x, by rw [← u']; simpa using y', by rw [← u]; simpa using y⟩
end theta_series_lie_algebra.derivation_eval_structure
