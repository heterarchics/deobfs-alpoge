import Proofs.bounded_resolution
import Proofs.bounded_equivalence_classes
import Proofs.bounded_complex_properties_2
import Proofs.coproduct_map_properties
import Proofs.rational_span_characterization

set_option autoImplicit false
noncomputable section
namespace diophantine_approximation_bounds_7.frame_homomorphism_existence
open almost_complex_lattice_automorphic almost_complex_lattice_automorphic.transfer_structure_congruence almost_complex_lattice_automorphic.transfer_structure_congruence.matroid_structure_entropy_decomposition_determinant_4 Matrix
open fast_growing_bounds_algebraic (compatible_embedding_structure growth_param_conditions fast_growing_structure complex_invariance)
variable {D D' E E' : data_bundle_almost_complex_lattice_automorphic} {e : Fin D.n ⊕ Fin D'.n ≃ Fin E.n}
theorem bilinear_form_decomposition_frame_homomorphism_existence (h : is_product_embedding e) (x y : vec_2 D.n ℚ) (x' y' : vec_2 D'.n ℚ) :
    probability_x e x x' ⬝ᵥ transpose_relation E.L ℚ *ᵥ probability_x e y y' = x ⬝ᵥ transpose_relation D.L ℚ *ᵥ y + x' ⬝ᵥ transpose_relation D'.L ℚ *ᵥ y' := by
  rw [L.ad_trace_bilinear_form, L.ad_trace_bilinear_form, L.ad_trace_bilinear_form, h.1, h.1, block_matrix_mul_equivalence_block_matrix_properties, trace, ← e.sum_comp, Fintype.sum_sum_type]
  simp only [diag_apply, block_matrix_apply, fromBlocks_apply₁₁, fromBlocks_apply₂₂, trace]
theorem sup_of_scaled_elements {e' : Fin D.n ⊕ Fin E.n ≃ Fin E'.n} (h : is_product_embedding e) (h' : is_product_embedding e') :
    ∃ U : nat_le_mul_class E'.n, E'.Sub U ∧ E'.valuation_divisibility_property_bounded_integer_matrix_constructions U 2 ∧ ∀ a b c, probability_x e' a (probability_x e b c) ∈ real_span_lie U ↔ a = b := by
  obtain ⟨U, m⟩ : ∃ U : nat_le_mul_class E'.n, ∀ a b c, probability_x e' a (probability_x e b c) ∈ U ↔ a = b :=
    ⟨LinearMap.eqLocus (LinearMap.funLeft ℚ ℚ fun i => e' (.inl i)) (LinearMap.funLeft ℚ ℚ fun i => e' (.inr (e (.inl i)))), fun a b c => by
      simp only [LinearMap.mem_eqLocus, funext_iff, LinearMap.funLeft_apply, matroid_structure_entropy_decomposition_determinant_4.coprod_map_apply_inl, matroid_structure_entropy_decomposition_determinant_4.coprod_map_apply_inr]⟩
  have o : ∀ {α : Type} (z : vec_2 E'.n α), ∃ a b c, z = probability_x e' a (probability_x e b c) := fun z => by
    obtain ⟨a, y, rfl⟩ := coprod_map_surjective (e := e') z
    obtain ⟨b, c, rfl⟩ := coprod_map_surjective (e := e) y
    exact ⟨a, b, c, rfl⟩
  refine ⟨U, fun x p x' p' => ?_, ⟨two_pos, fun z => ?_⟩, fun a b c => ?_⟩
  · obtain ⟨a, b, c, rfl⟩ := o x
    obtain ⟨a', b', c', rfl⟩ := o x'
    rw [h'.1, block_matrix_mul_vec_equivalence_block_matrix_properties, h.1, block_matrix_mul_vec_equivalence_block_matrix_properties, m, (m _ _ _).1 p, (m _ _ _).1 p']
  · obtain ⟨a, b, c, rfl⟩ := o z
    have k : ∀ a b c, cast_vec_int_to_rat (probability_x e' a (probability_x e b c)) = probability_x e' (cast_vec_int_to_rat a) (probability_x e (cast_vec_int_to_rat b) (cast_vec_int_to_rat c)) := fun a b c =>
      (coprod_map_comp Int.cast).trans (congrArg _ (coprod_map_comp Int.cast))
    refine ⟨probability_x e' (a + b) (probability_x e (a + b) (c + c)), by rw [k, m], fun x p => ?_⟩
    obtain ⟨a', b', c', rfl⟩ := o x
    rw [show _ - _ = probability_x e' (cast_vec_int_to_rat a - cast_vec_int_to_rat b) (probability_x e (cast_vec_int_to_rat b - cast_vec_int_to_rat a) 0) from funext fun i => by
      obtain ⟨j | j, rfl⟩ := e'.surjective i
      · simp [cast_vec_int_to_rat, matroid_structure_entropy_decomposition_determinant_4.coprod_map_apply_inl]; ring
      · obtain ⟨j | j, rfl⟩ := e.surjective j <;> simp [cast_vec_int_to_rat, matroid_structure_entropy_decomposition_determinant_4.coprod_map_apply_inl, matroid_structure_entropy_decomposition_determinant_4.coprod_map_apply_inr] <;> ring, bilinear_form_decomposition_frame_homomorphism_existence h', bilinear_form_decomposition_frame_homomorphism_existence h, (m _ _ _).1 p]
    simp only [sub_dotProduct, zero_dotProduct]
    ring
  · simp only [L.toR_mem_span_toR, coprod_map_comp, m]
    exact ⟨fun k => funext fun i => sub_eq_zero.1 ((Module.forall_dual_apply_eq_zero_iff ℚ _).1 fun φ => by
      rw [map_sub]; exact sub_eq_zero.2 (congrFun (k φ) i)), fun k φ => by rw [k]⟩
theorem hom_zero_case {α : Matrix (Fin D'.n) (Fin D.n) ℚ} (h : ∀ x, α * ad D.L ℚ x = ad D'.L ℚ (α *ᵥ x) * α) (k : ∀ y ∈ D.X, map_to_real_x α *ᵥ y + 0 ∈ D'.X) :
    compatible_embedding_structure D D' α 0 := by
  refine ⟨h, ⟨by simp [ad], Submodule.span_eq_bot.2 fun _ ⟨_, _, x, u, o⟩ => ?_⟩, k⟩
  have b : D'.Sub ⊥ := fun _ _ b hb => by rw [(Submodule.mem_bot ℚ).1 hb, mulVec_zero]; exact zero_mem _
  rw [o, (Submodule.mem_bot ℚ).1 ((sInf_le ⟨b, zero_mem _⟩ : D'.minimal_sub_object 0 ≤ ⊥) u), mulVec_zero]
theorem indicator_is_valid_rank {R : ℕ} (b : growth_param_conditions R) (p : Prop) [Decidable p] : fast_growing_bounds_algebraic.vanishing_ideal_cone_geometry R (if p then 1 else 0 : ℚ) := by
  have : 1 ≤ R := le_trans (by decide) b
  split_ifs
  exacts [by simpa using fast_growing_bounds_algebraic.tower_exp_and_integral_bounds.alpha_k_is_integer (K := ℚ) (c := 1) (by simpa using this) this, fast_growing_bounds_algebraic.tower_exp_and_integral_bounds.zero_bounded_tower_exp_and_integral_bounds this]
theorem identity_matrix_action_frame_homomorphism_existence (y : vec_2 D.n ℝ) : map_to_real_x (1 : sq_matrix D.n ℚ) *ᵥ y + 0 = y := by simp [map_to_real_x]
theorem exists_morphism_preserving_pairing (h : is_product_embedding e) : ∃ α : Matrix (Fin D'.n) (Fin E.n) ℚ, compatible_embedding_structure E D' α 0 ∧ (∀ R, growth_param_conditions R → fast_growing_bounds_algebraic.neighborhood_structure R α) ∧
    ∀ x x', map_to_real_x α *ᵥ probability_x e x x' + 0 = x' := by
  obtain ⟨α, a⟩ : ∃ α : Matrix (Fin D'.n) (Fin E.n) ℚ, ∀ i j, α i j = if e (.inr i) = j then 1 else 0 := ⟨of _, fun _ _ => rfl⟩
  have k : ∀ x x', α *ᵥ probability_x e x x' = x' := fun x x' => funext fun i => by simp [a, mulVec, dotProduct, matroid_structure_entropy_decomposition_determinant_4.coprod_map_apply_inr]
  have k' : ∀ x x', map_to_real_x α *ᵥ probability_x e x x' + 0 = x' := fun x x' => funext fun i => by
    simp [a, map_to_real_x, mulVec, dotProduct, apply_ite (Rat.cast : ℚ → ℝ), matroid_structure_entropy_decomposition_determinant_4.coprod_map_apply_inr]
  refine ⟨α, hom_zero_case (fun x => ext_iff_mulVec.2 fun z => ?_) fun y u => ?_, fun R b i j => a i j ▸ indicator_is_valid_rank b _, k'⟩
  · obtain ⟨x, x', rfl⟩ := coprod_map_surjective (e := e) x
    obtain ⟨z, z', rfl⟩ := coprod_map_surjective (e := e) z
    rw [← mulVec_mulVec, ← mulVec_mulVec, h.1, block_matrix_mul_vec_equivalence_block_matrix_properties, k, k, k]
  · obtain ⟨x, x', rfl⟩ := coprod_map_surjective (e := e) y
    rw [k']
    exact ((h.2.1 _ _).1 u).2
open fast_growing_bounds_algebraic.K
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 200000
variable {F : ℕ → ℕ} (g : fast_growing_structure F) {R : ℕ} (b : growth_param_conditions R) {κ ι a c d : Type} [Fintype κ] [Fintype ι] [Fintype a] [Fintype c] [Fintype d]
include g b
theorem multilinear_composition_bound (n1 : Fintype.card κ ≤ R) (shift_two : Fintype.card ι ≤ R) (degree_triple : Fintype.card a ≤ R) (square_cubic_bound : Fintype.card c ≤ R) (triple_product_cubic_bound : Fintype.card d ≤ R)
    (α : ι → κ →₀ ℕ) (n : ∀ i k, α i k ≤ R) {H : (κ × d → ℂ) → Prop} {G : (d → ℂ) × (a → ℂ) → Prop} {G' : (d → ℂ) × (c → ℂ) → Prop}
    (h : complex_invariance R H) (k : complex_invariance R G) (k' : complex_invariance R G') : complex_invariance (F^[40] R) fun z : (ι × a → ℂ) × (c → ℂ) => ∃ (u : κ → ℂ) (v : d → ℂ) (w : a → ℂ),
      H (fun i => u i.1 * v i.2) ∧ G (v, w) ∧ G' (v, z.2) ∧ ∀ i, z.1 i = (∏ k ∈ (α i.1).support, u k ^ α i.1 k) * w i.2 := by
  have := bounded_equivalence_extension.sc_from_growth holds_free_lattice_evaluation.K_satisfies_bounded_equivalence_instance g b
  have : sc_reaches_class (sc_from_growth g b) (Fintype.card κ) 0 := ⟨n1⟩
  have : sc_reaches_class (sc_from_growth g b) (Fintype.card ι) 0 := ⟨shift_two⟩
  have : sc_reaches_class (sc_from_growth g b) (Fintype.card a) 0 := ⟨degree_triple⟩
  have : sc_reaches_class (sc_from_growth g b) (Fintype.card c) 0 := ⟨square_cubic_bound⟩
  have : sc_reaches_class (sc_from_growth g b) (Fintype.card d) 0 := ⟨triple_product_cubic_bound⟩
  have : ∀ i k, sc_reaches_class (sc_from_growth g b) (α i k) 0 := fun i k => ⟨n i k⟩
  have := (class_bounded_equivalence.of_exists_and_bound (s := sc_from_growth g b) h).comp
  have := (class_bounded_equivalence.of_exists_and_bound (s := sc_from_growth g b) k).comp
  have := (class_bounded_equivalence.of_exists_and_bound (s := sc_from_growth g b) k').comp
  exact bounded_equivalence_monotone (sc_from_growth g b) 40
theorem existential_quantifier_elimination (n1 : Fintype.card κ ≤ R) (square_cubic_bound : Fintype.card c ≤ R) {G : (κ → ℂ) × (c → ℂ) → Prop} (k : complex_invariance R G) :
    complex_invariance (F^[9] R) fun x => ∃ y, G (x, y) := by
  have := bounded_equivalence_extension.sc_from_growth holds_free_lattice_evaluation.K_satisfies_bounded_equivalence_instance g b
  have : sc_reaches_class (sc_from_growth g b) (Fintype.card κ) 0 := ⟨n1⟩
  have : sc_reaches_class (sc_from_growth g b) (Fintype.card c) 0 := ⟨square_cubic_bound⟩
  have := (class_bounded_equivalence.of_exists_and_bound (s := sc_from_growth g b) k).comp
  exact bounded_equivalence_monotone (sc_from_growth g b) 9
end diophantine_approximation_bounds_7.frame_homomorphism_existence
