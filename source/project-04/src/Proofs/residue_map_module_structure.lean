import Proofs.derivation_adjoin_trace
set_option autoImplicit false

namespace transcendence_bounded_freeness.char_zero_reduction_valuation.reduction_modulo_prime
open transcendence_bounded_freeness.dual_pair_separation hiding good_ring def_bounded_approximation_arrays_2 GoodValuationFamily exists_reduction_family uniform_over_all_families reduction_preserves_module_structure reduction_preserves_trace_and_derivatives existence_of_bounding_finset good_function_structure_probabilistic_independence_bounds is_special_valuation_point uniform_inductive_bound finite_net_property valuation_ring_axiom fg_intersection_closed valuation_bound_on_basis reduction_main_inequality main_theorem_implication_chain_foundations corollary_implication_foundations
variable {𝕜 : Type} [Field 𝕜] [CharZero 𝕜] [Algebra.IsAlgebraic ℚ 𝕜]
open Filter Submodule
noncomputable section
section
variable {K L : Type} [Field K] [Field L] (α : K →+* L)
theorem alpha_additive (a b : L) : algebra_trace α (a + b) = algebra_trace α a + algebra_trace α b := by
  letI := α.toAlgebra
  exact (Algebra.trace K L).map_add a b
theorem map_smul_comm (c : K) (a : L) : algebra_trace α (α c * a) = c * algebra_trace α a := by
  letI := α.toAlgebra
  exact (congrArg (Algebra.trace K L) (Algebra.smul_def c a).symm).trans ((Algebra.trace K L).map_smul c a)
theorem eventually_exists_reduction_map {W : def_bounded_approximation_arrays_2 𝕜} (r : GoodValuationFamily W) [Algebra 𝕜 K] [good_ring 𝕜 K] [Algebra 𝕜 L] [good_ring 𝕜 L]
    (c : ∀ q, α (algebraMap 𝕜 K q) = algebraMap 𝕜 L q) {g : L} (h : algebra_trace α g ≠ 0) : ∀ᶠ p in approximation_transfer_3, ∃ β, compatible_ring_hom_pair (W K p) (W L p) α β ∧
    ∀ a ∈ W L p, algebra_trace α a ∈ W K p ∧ algebra_trace β (reduction_mod_W _ a) = reduction_mod_W _ (algebra_trace α a) := by
  letI := α.toAlgebra
  haveI : IsScalarTower 𝕜 K L := .of_algebraMap_eq fun q => (c q).symm
  have fd : FiniteDimensional K L := by
    by_contra n
    exact h (LinearMap.congr_fun (Algebra.trace_eq_zero_of_not_exists_basis K fun ⟨_, ⟨b⟩⟩ => n (Module.Finite.of_basis b)) g)
  filter_upwards [(reduction_preserves_trace_and_discriminant_foundations_2 W r K L).1 fd, r.map K L ⟨α, c⟩] with p h1 h2
  obtain ⟨β, e⟩ := reduction_map_lift_ringHom α h2
  exact ⟨β, e, (@h1 ⟨β, e⟩).2⟩
end

variable (W : def_bounded_approximation_arrays_2 𝕜) {ν : dimension_parameters} {Ω Y R : Type} [Field Ω] [Field Y] [Field R] [Algebra 𝕜 Ω] [Algebra 𝕜 Y] [Algebra 𝕜 R]
  [Algebra Ω R] [Algebra Y R] (S : construction_data_foundations ν Ω Y R)
structure reduction_structure_residue_map_module_structure (p : ℕ) [CompatibleResidueMapClass (W Ω p) (W R p)] (S' : construction_data_foundations ν (residue_field_of_W (W Ω p)) (residue_field_of_W (W Y p)) (residue_field_of_W (W R p))) : Prop where
  y : S'.y = reduction_mod_W _ ∘ S.y
  x : S'.x = reduction_mod_W _ ∘ S.x
  φ : ∀ a, S'.φ (reduction_mod_W _ a) = reduction_mod_W _ (S.φ a)
  lam : S'.lam = reduction_mod_W _ S.lam ∧ reduction_mod_W (W R p) S.lam ≠ 0
  τ : ∀ g ∈ W R p, S'.τ (reduction_mod_W _ g) = reduction_mod_W _ (S.τ g)
variable (ν Ω Y R) in
abbrev tangent_space_structure := ∀ (p : ℕ) [CompatibleResidueMapClass (W Ω p) (W R p)] [CompatibleResidueMapClass (W Y p) (W R p)], construction_data_foundations ν (residue_field_of_W (W Ω p)) (residue_field_of_W (W Y p)) (residue_field_of_W (W R p)) →
  Submodule (residue_field_of_W (W Ω p)) (residue_field_of_W (W R p))
def G (U : Submodule Ω R) (f : tangent_space_structure W ν Ω Y R) : Prop :=
  U.FG ∧ ∀ᶠ p in approximation_transfer_3, ∀ [CompatibleResidueMapClass (W Ω p) (W R p)] [CompatibleResidueMapClass (W Y p) (W R p)] S', reduction_structure_residue_map_module_structure W S p S' → f p S' = map_stab _ _ U
variable {W S} {U U' : Submodule Ω R} {f f' : tangent_space_structure W ν Ω Y R}
theorem G.le (h : G W S U f) (h' : G W S U' f') (l : U ≤ U') :
    ∀ᶠ p in approximation_transfer_3, ∀ [CompatibleResidueMapClass (W Ω p) (W R p)] [CompatibleResidueMapClass (W Y p) (W R p)] S', reduction_structure_residue_map_module_structure W S p S' → f p S' ≤ f' p S' := by
  filter_upwards [h.2, h'.2] with p a b _ _ S' d
  rw [a S' d, b S' d]; exact colon_mono_residue_map_module_structure l
variable [good_ring 𝕜 Ω] [good_ring 𝕜 R] [IsScalarTower 𝕜 Ω R] (full_closure_structure_instance : reduction_preserves_module_structure 𝕜) (r : GoodValuationFamily W)
include full_closure_structure_instance r
theorem G_span_finite {s : Set R} (n : s.Finite)
    (h : ∀ᶠ p in approximation_transfer_3, ∀ [CompatibleResidueMapClass (W Ω p) (W R p)] [CompatibleResidueMapClass (W Y p) (W R p)] S', reduction_structure_residue_map_module_structure W S p S' → f p S' = span _ (reduction_mod_W _ '' s)) : G W S (span Ω s) f := by
  refine ⟨fg_span n, ?_⟩
  filter_upwards [h, (full_closure_structure_instance W r Ω R).2.2.1 s n] with p a b _ _ S' d
  rw [a S' d, b.1]
theorem G_mul_residue_map_module_structure (h : G W S U f) (h' : G W S U' f') : G W S (U * U') fun p _ _ S' => f p S' * f' p S' := by
  refine ⟨h.1.mul h'.1, ?_⟩
  filter_upwards [h.2, h'.2, ((full_closure_structure_instance W r Ω R).2.2.2 U U' h.1 h'.1).1] with p a b c _ _ S' d
  rw [a S' d, b S' d, c.1]
theorem G_sup (h : G W S U f) (h' : G W S U' f') : G W S (U ⊔ U') fun p _ _ S' => f p S' ⊔ f' p S' := by
  refine ⟨h.1.sup h'.1, ?_⟩
  filter_upwards [h.2, h'.2, ((full_closure_structure_instance W r Ω R).2.2.2 U U' h.1 h'.1).1] with p a b c _ _ S' d
  rw [a S' d, b S' d, c.2.1]
theorem G_pow (h : G W S U f) (n : ℕ) : G W S (U ^ n) fun p _ _ S' => f p S' ^ n := by
  induction n with
  | zero =>
    rw [pow_zero, one_eq_span]
    exact G_span_finite full_closure_structure_instance r (Set.finite_singleton 1) (.of_forall fun p _ _ S' _ => by rw [pow_zero, one_eq_span, Set.image_singleton, norm_one_residue_norm_map])
  | succ n ih => simpa only [pow_succ] using G_mul_residue_map_module_structure full_closure_structure_instance r ih h
theorem G_map (h : G W S U f) (a : ℕ) : G W S (U.map (S.T a)) fun p _ _ S' => (f p S').map (S'.T a) := by
  obtain ⟨s, n, rfl⟩ := fg_def.1 h.1
  rw [map_span]
  refine G_span_finite full_closure_structure_instance r (n.image _) ?_
  filter_upwards [h.2, (full_closure_structure_instance W r Ω R).2.2.1 s n, (eventually_all_finite n).2 fun g _ => r.mem R g] with p b c m _ _ S' d
  rw [b S' d, c.1, map_span, Set.image_image, Set.image_image]
  refine congrArg _ (Set.image_congr fun g k => ?_)
  have i := reduction_nonzero_inv_mem d.lam.2
  show S'.τ (S'.lam⁻¹ ^ a * reduction_mod_W _ g) = reduction_mod_W _ (S.τ (S.lam⁻¹ ^ a * g))
  rw [d.lam.1, ← residue_map_inv d.lam.2, ← reduction_map_pow i, ← indicator_multiplicative_on_set (pow_mem i a) (m g k), d.τ _ (mul_mem (pow_mem i a) (m g k))]
variable (S)
theorem G_V : G W S S.V fun _ _ _ S' => S'.V :=
  G_span_finite full_closure_structure_instance r (Set.finite_range _) (.of_forall fun p _ _ S' d => by rw [construction_data_foundations.V, d.x, Set.range_comp])
theorem G_V_pow (n : ℕ) : G W S (S.V ^ n) fun _ _ _ S' => S'.V ^ n := G_pow full_closure_structure_instance r (G_V S full_closure_structure_instance r) n
theorem G_P : G W S S.P fun _ _ _ S' => S'.P :=
  G_span_finite full_closure_structure_instance r ((Set.finite_range _).insert 1) (.of_forall fun p _ _ S' d => by
    rw [construction_data_foundations.P, d.y, Set.image_insert_eq, norm_one_residue_norm_map, ← Set.range_comp]
    exact congrArg (fun u => span _ (insert 1 (Set.range u))) (funext fun i => reduction_map_compat_algebraMap _))
theorem G_residue_map_module_structure : G W S S.lam_phi_x_submodule fun _ _ _ S' => S'.lam_phi_x_submodule := by
  refine G_span_finite full_closure_structure_instance r (Set.finite_range _) ?_
  filter_upwards [eventually_all.2 fun i => r.mem R (S.φ (S.x i))] with p m _ _ S' d
  rw [construction_data_foundations.lam_phi_x_submodule, ← Set.range_comp]
  refine congrArg (fun u => span _ (Set.range u)) (funext fun i => ?_)
  rw [d.x, d.lam.1, Function.comp_apply, Function.comp_apply, d.φ, indicator_multiplicative_on_set (reduction_nonzero_implies_mem d.lam.2) (m i)]
theorem G_E (n : ℕ) : ∀ a, G W S (S.E n a) fun _ _ _ S' => S'.E n a := by
  induction n with
  | zero => exact fun a => G_V_pow S full_closure_structure_instance r _
  | succ n ih => exact fun a => G_sup full_closure_structure_instance r (G_V_pow S full_closure_structure_instance r _) (G_map full_closure_structure_instance r (ih _) a)

end
end transcendence_bounded_freeness.char_zero_reduction_valuation.reduction_modulo_prime
namespace transcendence_bounded_freeness.char_zero_reduction_valuation
open transcendence_bounded_freeness.dual_pair_separation hiding good_ring def_bounded_approximation_arrays_2 GoodValuationFamily exists_reduction_family uniform_over_all_families reduction_preserves_module_structure reduction_preserves_trace_and_derivatives existence_of_bounding_finset good_function_structure_probabilistic_independence_bounds is_special_valuation_point uniform_inductive_bound finite_net_property valuation_ring_axiom fg_intersection_closed valuation_bound_on_basis reduction_main_inequality main_theorem_implication_chain_foundations corollary_implication_foundations
variable {𝕜 : Type} [Field 𝕜] [CharZero 𝕜] [Algebra.IsAlgebraic ℚ 𝕜]
open reduction_modulo_prime Filter Submodule
theorem specialization_to_alg_closed_extension (full_closure_structure_instance : reduction_preserves_module_structure 𝕜) : existence_of_bounding_finset 𝕜 := fun W r ν a n e Ω Y R _ _ _ _ _ _ _ _ _ _ _ _ S ok triple_y_one_one_y_inv => by
  haveI := trivial_extension_instance (𝕜 := 𝕜)
  obtain ⟨t₁, t₂, t₃⟩ := ok.tow
  haveI : IsScalarTower 𝕜 Ω R := .of_algebraMap_eq fun q => by
    rw [IsScalarTower.algebraMap_apply 𝕜 Y R, IsScalarTower.algebraMap_apply 𝕜 Ω Y, ← IsScalarTower.algebraMap_apply Ω Y R]
  obtain ⟨⟨D₁, f₁⟩, ⟨D₂, f₂⟩, D, f₃, ring_int_embedding, hτ⟩ := ok.fr
  obtain ⟨g₀, degree_bound_s⟩ : ∃ g, S.τ g ≠ 0 := by_contra fun k => ok.binomial_poly_def.2.1 (LinearMap.ext fun g => by_contra fun z => k ⟨g, z⟩)
  obtain ⟨Δ, d1, d2, d3⟩ := triple_y_one_one_y_inv.del
  have fd : FiniteDimensional Y R := ⟨fg_def.2 ⟨_, Set.finite_range _, ok.bas.2.1⟩⟩
  have V := G_V_pow S full_closure_structure_instance r
  have c := Set.finite_le_nat ν.c
  filter_upwards [(reduction_preserves_trace_and_discriminant_foundations_2 W r Ω Ω).2 _ _ _ f₁, (reduction_preserves_trace_and_discriminant_foundations_2 W r Y Y).2 _ _ _ f₂, (reduction_preserves_trace_and_discriminant_foundations_2 W r R R).2 _ _ _ f₃,
    eventually_exists_reduction_map (S.φ : R →+* R) r (S.φ.restrictScalars 𝕜).commutes (hτ g₀ ▸ degree_bound_s),
    eventually_ne_zero_valuation r ring_int_embedding, eventually_ne_zero_valuation r ok.binomial_poly_def.1, eventually_ne_zero_valuation r degree_bound_s, r.mem R g₀, eventually_ne_zero_valuation r d2, eventually_all.2 fun b => r.mem R (S.φ (S.z b)),
    (full_closure_structure_instance W r 𝕜 R).2.2.1 _ (Set.finite_range S.x), (full_closure_structure_instance W r Ω Y).2.2.1 _ (Set.finite_range S.y),
    (full_closure_structure_instance W r Y R).2.2.1 _ (Set.finite_range S.m), r.ind Y R _ _ ok.bas.1, (reduction_preserves_trace_and_discriminant_foundations_2 W r Y R).1 fd, (V ν.d).2,
    (V _).le (G_mul_residue_map_module_structure full_closure_structure_instance r (G_P S full_closure_structure_instance r) (V _)) ok.int.1,
    (eventually_all_finite c).2 fun j _ => (V j).2.and (G_pow full_closure_structure_instance r (G_P S full_closure_structure_instance r) j).2,
    (G_residue_map_module_structure S full_closure_structure_instance r).le (V _) ok.binomial_poly_def.2.2.1, (V _).le (G_mul_residue_map_module_structure full_closure_structure_instance r (G_residue_map_module_structure S full_closure_structure_instance r) (V _)) ok.binomial_poly_def.2.2.2,
    (eventually_all_finite c).2 fun j k => (G_map full_closure_structure_instance r (G_mul_residue_map_module_structure full_closure_structure_instance r (V _) (G_E S full_closure_structure_instance r n a)) _).le
      (G_mul_residue_map_module_structure full_closure_structure_instance r (V j) (G_E S full_closure_structure_instance r n a)) (triple_y_one_one_y_inv.stab_u j k), (V e).2, (V (e + a - (ν.κ + 1))).2, (G_E S full_closure_structure_instance r n a).2]
    with p h1 h2 h3 h4 element_from_galois_index ul case_split_complex_function entropy_bound_m reduction_bound_2 congruent_aeval_int_mvPolynomial large_exponent_constant degree_formula_local_embedding_approximation unit_shift_lemma pair_four_eq_neg pair_five_eq_inv v1 v2 v3 bound_g_by_beta_J height_one_spectrum_at_five v6 colon_bound_2 colon_bound h_triple_bound _ _ _ _ _ _
  obtain ⟨β, box_power, box_scalar_multiple⟩ := h4
  obtain ⟨D', f', d'⟩ := h3
  have cm : ∀ x, β (algebraMap (residue_field_of_W (W Ω p)) _ x) = algebraMap _ _ x := fun x => by
    obtain ⟨x, -, rfl⟩ := residue_map_surjective_residue_ring_homomorphism x
    rw [reduction_map_compat_algebraMap, box_power.2]; exact congrArg _ (S.φ.commutes x)
  let S' : construction_data_foundations ν (residue_field_of_W (W Ω p)) (residue_field_of_W (W Y p)) (residue_field_of_W (W R p)) := ⟨reduction_mod_W _ ∘ S.t, reduction_mod_W _ ∘ S.y, reduction_mod_W _ ∘ S.x, reduction_mod_W _ ∘ S.m, ⟨β, cm⟩, reduction_mod_W _ S.lam,
    ⟨⟨fun g => algebra_trace β (g / reduction_mod_W _ (witness_determinant D (S.φ ∘ S.z))), fun x y => by rw [add_div, alpha_additive]⟩, fun x g => by
      show algebra_trace β (x • g / _) = x • algebra_trace β (g / _)
      rw [Algebra.smul_def, Algebra.smul_def, mul_div_assoc, ← map_smul_comm, cm]⟩⟩
  have d : reduction_structure_residue_map_module_structure W S p S' := ⟨rfl, rfl, box_power.2, ⟨rfl, ul⟩, fun g m => by
    show algebra_trace β (_ / _) = _
    rw [hτ, div_eq_mul_inv, div_eq_mul_inv, ← residue_map_inv element_from_galois_index, ← indicator_multiplicative_on_set m (reduction_nonzero_inv_mem element_from_galois_index), (box_scalar_multiple _ (mul_mem m (reduction_nonzero_inv_mem element_from_galois_index))).2]⟩
  have e2 : Sum.elim (algebraMap (residue_field_of_W (W Ω p)) (residue_field_of_W (W Y p)) ∘ S'.t) S'.y = reduction_mod_W _ ∘ Sum.elim (algebraMap Ω Y ∘ S.t) S.y :=
    funext fun i => by cases i; exacts [reduction_map_compat_algebraMap _, rfl]
  have eval_rename_sum_inr_eq_aeval_map : S'.z = reduction_mod_W _ ∘ S.z := by rw [construction_data_foundations.z, e2]; exact funext fun i => reduction_map_compat_algebraMap _
  have h_wronskian_commute : witness_determinant D' (S'.φ ∘ S'.z) = reduction_mod_W _ (witness_determinant D (S.φ ∘ S.z)) := by
    rw [witness_determinant, witness_determinant, reduction_map_det (Matrix.of fun i j => D i ((S.φ ∘ S.z) j)) fun i j => (d' i _ (congruent_aeval_int_mvPolynomial j)).1, eval_rename_sum_inr_eq_aeval_map]
    exact congrArg Matrix.det (Matrix.ext fun i j => (congrArg (D' i) (d.φ _)).trans (d' i _ (congruent_aeval_int_mvPolynomial j)).2)
  have linear_form_in_pi_rho := fun U x => ((full_closure_structure_instance W r Ω R).2.1 p U x).1
  refine ⟨S', ⟨⟨is_scalar_tower_map ok.tow.1, is_scalar_tower_map ok.tow.2.1, is_scalar_tower_map ok.tow.2.2⟩, ok.two, ⟨h1.imp fun _ h => h.1, ?_, D', ?_, ?_, fun g => ?_⟩, ?_, ?_,
    ⟨pair_four_eq_neg, ?_, fun l => ?_⟩, ⟨v2 S' d, fun j k g m => ?_⟩, ul, fun z => case_split_complex_function ?_, bound_g_by_beta_J S' d, height_one_spectrum_at_five S' d⟩,
    ⟨triple_y_one_one_y_inv.le, fun j k => v6 j k S' d, reduction_mod_W _ Δ, ?_, reduction_bound_2, fun g m => ?_⟩, rfl, rfl, rfl, h_triple_bound S' d⟩
  · rw [e2]; exact h2.imp fun _ h => h.1
  · rw [eval_rename_sum_inr_eq_aeval_map]; exact f'
  · rw [h_wronskian_commute]; exact element_from_galois_index
  · rw [h_wronskian_commute]; rfl
  · rw [d.x, Set.range_comp (reduction_mod_W _), ← large_exponent_constant.1]
    rintro _ (rfl | ⟨i, rfl⟩)
    · rw [← norm_one_residue_norm_map]; exact map_mem_colon (ok.lin (.inl rfl))
    · rw [d.y, Function.comp_apply, Function.comp_apply, reduction_map_compat_algebraMap]; exact map_mem_colon (ok.lin (.inr ⟨i, rfl⟩))
  · rw [d.y, Set.range_comp]; exact degree_formula_local_embedding_approximation.2 ok.top
  · show span _ (Set.range (reduction_mod_W _ ∘ S.m)) = ⊤
    rw [Set.range_comp, ← unit_shift_lemma.1, ok.bas.2.1, colon_top_eq_top]
  · exact (v1 S' d).ge (map_mem_colon (ok.bas.2.2 l))
  · obtain ⟨g, m1, double_poly_map, rfl⟩ := linear_form_in_pi_rho _ _ (((v3 j k).1 S' d).le m)
    rw [(pair_five_eq_inv.2 g double_poly_map).2, reduction_map_compat_algebraMap]
    exact ((v3 j k).2 S' d).ge (map_mem_colon (ok.int.2 j k g m1))
  · rw [← d.τ _ entropy_bound_m, z, LinearMap.zero_apply]
  · exact (colon_bound_2 S' d).ge (map_mem_colon d1)
  · obtain ⟨g, m1, double_poly_map, rfl⟩ := linear_form_in_pi_rho _ _ ((h_triple_bound S' d).le m)
    rw [← indicator_multiplicative_on_set (reduction_nonzero_implies_mem reduction_bound_2) double_poly_map]
    exact (colon_bound S' d).ge (map_mem_colon (d3 g m1))
end transcendence_bounded_freeness.char_zero_reduction_valuation
