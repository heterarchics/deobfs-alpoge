import Proofs.smooth_formal_completion
import Proofs.bounded_field_degree_2
import Proofs.unit_lift_preservation
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [fast_growing_bounds_algebraic.bounded_field_degree_framework.sc_extended_class]
set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.pade_approximation_main
open Matrix filtration_structure_module_map_teichmuller_2 filtration_structure_module_map_teichmuller_2.K filtration_structure_module_map_teichmuller_2.A filtration_structure_module_map_teichmuller_2.filtration_structure_filtration_weight_decomposition MvPolynomial
open Lie (is_good_transform)
open matrix_degree_bounded (multiplier_structure transpose_2 le_pow_base_bound Over renaming_disjoint_prop)
open Ideal (mem_span_singleton)
open Ideal.Quotient (mk mk_surjective)
variable {p m : ℕ} {R A B W O κ' : Type} [CommRing R] [CommRing A] [CommRing B] [CommRing W] [CommRing O]
variable {D : data_bundle_almost_complex_lattice_automorphic} {𝒞 : D.galois_descent_data_approximation_admissibility} [Fact p.Prime] {e : p_adic_data_structure D 𝒞 p} {L N M : ℕ} {κ : sq_matrix D.n (contraction_like_map p)}
theorem level_9_transfer_property_existence (w : loc_global_hypotheses) (el : formal_etale_algebraic_uniqueness) (term_soudpy : etale_standard_property) (cl : auxiliary_condition_c) (quarter_min : theta_functoriality) (scaling_factor_existence : step7_existence_of_E0) (etale_and_subring : over_relation_property_level8) (up : tower_positive_condition_at_parameter_two) : level_9_transfer_property := almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.tower_positive_condition.up (
  inductive_step_combine_two scaling_factor_existence <| inductive_step_combine_two etale_and_subring <| inductive_step_combine_two up <| base_case_30_times_one fun D 𝒞 p _ e _ h3 _ up _ etale_and_subring _ ⟨E₀, scaling_factor_existence⟩ M countable_mv_polynomial a m O _ j φ ⟨o, _, _, k⟩ N a' m' c map_ofReal_formula η g κ x _ x' Γ matrix_compatibility_under_map _ _ _ P i f h => by
  obtain ⟨U, x₀, t₀, u⟩ := int_valuation quarter_min (option_degree_weight w e.toLoc) ⟨a'.list_to_fin_function, a'.exists_compl_x⟩ (top_A a')
  obtain ⟨y₀, one_le_y_x, rfl⟩ := u O j (x'.comp η) o.2
  obtain ⟨B, _, ι, ζ, h1, h2, h4, h5⟩ := quarter_min p _ _ U.S η hasDerivAt_product_scaled ⟨c.list_to_fin_function, c.exists_compl_x⟩ (etale_and_subring M countable_mv_polynomial c map_ofReal_formula M countable_mv_polynomial a' m' η g 1 base_case_property_pade_approximation_main matrix_compatibility_under_map) x₀ U.pad.1
  obtain ⟨y, ⟨rfl, rfl⟩, -⟩ := h5 O y₀ x' o.2 one_le_y_x.symm
  have ev : ∀ (T : Type) [CommRing T] (z : B →+* T) (ξ : a.R →+* T) (Δ : sq_matrix e.s.N T), (f.eval₂ (C.comp (ι.comp U.j)) (Sum.elim (X ∘ Sum.inl)
      (Sum.elim (C.comp ζ) fun l => (g⁻¹.1.map (C.comp ζ) * of fun r s => X (Sum.inr (r, s)) :
        sq_matrix e.s.N (MvPolynomial (a.R ⊕ Fin e.s.N × Fin e.s.N) B)) l.1 l.2))).eval₂ z (Sum.elim ξ fun l => Δ l.1 l.2) =
      val e a c (z.comp (ι.comp U.j)) ξ (z.comp ζ) (g⁻¹.1.map (z.comp ζ) * Δ) f := fun T _ z ξ Δ =>
    (hom_eval₂ f _ (eval₂Hom z _) _).trans (congrArg₂ f.eval₂ (RingHom.ext fun _ => eval₂Hom_C _ _ _) (funext (by
      rintro (_ | _ | _) <;> simp [Matrix.mul_apply])))
  have inv_apply_2 : ∀ (T : Type) [CommRing T] (z : c.R →+* T) (s : GL (Fin e.s.N) c.R) (Δ : sq_matrix e.s.N T), s⁻¹.1.map z * (s.1.map z * Δ) = Δ :=
    fun T _ z s Δ => by rw [← mul_assoc, ← Matrix.map_mul, Units.inv_mul, Matrix.map_one _ (map_zero z) (map_one z), one_mul]
  have := divisibility_transfer_via_lift el term_soudpy cl (option_degree_weight w e.toLoc) ⟨a'.list_to_fin_function, a'.exists_compl_x⟩ (top_A a') (U := U.up ι h1 h2) (x := ζ.comp η)
    (fun l => (DFunLike.congr_fun h4 _).trans (congrArg ι (t₀ l))) o k y (Sum.elim x fun l : Fin e.s.N × Fin e.s.N => (g.1.map (y.comp ζ) * Γ) l.1 l.2)
    {s | ∃ α r, ∃ (ξ : a.R →+* e.W) (Δ : sq_matrix e.s.N e.W), s.2 = Sum.elim ξ (fun l : Fin e.s.N × Fin e.s.N => Δ l.1 l.2) ∧ weight_lattice_closure e N α r ∧
      principal_element_conditions e N a a' κ α r (e.ι.comp ξ) (e.ι.comp s.1) (Δ.map e.ι)} i (fun F q => by
      have := p_pow_div_val_induction_step scaling_factor_existence countable_mv_polynomial m m' P i (rename (Sum.elim (Sum.inr ∘ Sum.inl) (Sum.map id Sum.inr)) F) fun α r ξ index_map_2 Δ s t =>
        (q (index_map_2, _) ⟨α, r, ξ, Δ, rfl, s, t⟩).trans (dvd_of_eq (by
          rw [val, eval₂_rename]; exact congrArg (F.eval₂ _) (funext (by rintro (_ | _ | _) <;> rfl))))
      rw [val, eval₂_rename] at this
      exact this.trans (dvd_of_eq (congrArg (F.eval₂ _) (funext (by rintro (_ | _ | _) <;> rfl))))) _ (by
      rintro ⟨index_map_2, _⟩ ⟨α, r, ξ, Δ, rfl, s, t⟩ z q (rfl : _ = index_map_2)
      refine Dvd.dvd.trans (divisibility_reflects_along_inclusion e.toLoc ?_) (ev _ z ξ Δ).symm.dvd
      obtain ⟨E, n⟩ := t.2.2.elim fun _ t => t.elim fun _ t => up _ a' m' c map_ofReal_formula η g (e.ι.comp (z.comp ζ)) _ _ matrix_compatibility_under_map t.2.1
      rw [map_pow, map_natCast, valuation_commutes_with_ring_hom, show z.comp (ι.comp U.j) = _ from q]
      refine h α r _ _ _ s (compose_over_data h3 (dvd_mul_right _ _) matrix_compatibility_under_map n ?_)
      rwa [← inv_apply_2 _ (z.comp ζ) g⁻¹ Δ, Matrix.map_mul] at t)
  rwa [ev, inv_apply_2] at this)
def maximality_lift_property : Prop := tower_positive_condition (term_lkhxgh := (fast_growing_bounds_algebraic.Y.tower_10_pow_100 8)) (Sₜ := fast_growing_bounds_algebraic.Y.bound_predicate.top) fun {_ _ p _} e _ => uniform_over_coprime e fun {L} a => ∀ a' ∈ e.𝒜 L, ∀ N κ (O : Type) [CommRing O] (j : e.W →+* O) x x' Γ,
  p_adic_complete_regular p O → (project_onto_lie_g p O).IsMaximal → pairing_with_nu_definition e N a a' κ j x x' Γ → e7_structure e a j x
theorem level_8_condition_holds (w : loc_global_hypotheses) (el : formal_etale_algebraic_uniqueness) (term_soudpy : etale_standard_property) (cl : auxiliary_condition_c) (quarter_min : theta_functoriality) (twisted_eval_hom : p_henselian_ring_conditions) (scaling_factor_existence : step7_existence_of_E0) (nb : proposition_param_7) : maximality_lift_property := almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.tower_positive_condition.up (
  inductive_step_combine_two scaling_factor_existence <| inductive_step_combine_two nb <| base_case_30_times_one fun D 𝒞 p _ e _ h3 _ nb _ ⟨E₀, scaling_factor_existence⟩ M countable_mv_polynomial a m a' m' N κ O _ j x x' Γ o k P => by
  obtain ⟨U, x₀, t₀, u⟩ := int_valuation quarter_min (option_degree_weight w e.toLoc) ⟨a.list_to_fin_function, a.exists_compl_x⟩ (top_A a)
  obtain ⟨y₀, rfl, rfl⟩ := u O j x o.2
  obtain ⟨V, π, y, h1, h2, rfl⟩ := swap_sum_components (option_degree_weight w e.toLoc) twisted_eval_hom o.2 k.isPrime y₀
  rw [h1.pair_element] at P ⊢
  by_contra n
  refine k.ne_top ((Ideal.eq_top_iff_one _).2 (mem_span_singleton.2 ?_))
  simpa using divisibility_transfer_via_lift el term_soudpy cl (option_degree_weight w e.toLoc) ⟨a.list_to_fin_function, a.exists_compl_x⟩ (top_A a) (x := π.comp x₀) (fun l => (congrArg π (t₀ l)).trans (h1.2 l)) o k y _
    {s | ∃ r E, a.is_pull_family (e.ι.comp s.1) r E} 1 (fun F q => p_pow_div_val_induction_step scaling_factor_existence countable_mv_polynomial m m' P 1 F fun α r ξ index_map_2 Δ _ ⟨_, _, E, _, t, _⟩ => q (ξ, _) ⟨r, E, t⟩) 1
    fun s ⟨r, E, t⟩ z q v => (n ⟨_, r, E, t, fun c d => by
      obtain ⟨b, hb⟩ := ((nb M countable_mv_polynomial a m).1 c d).2 V.S V.j (π.comp x₀) V.pad h2
      exact ⟨b, congrArg e.ι ((DFunLike.congr_fun q b).symm.trans ((congrArg z hb).trans (DFunLike.congr_fun v c))),
        (congrArg y hb).symm⟩⟩).elim)
def unit_lift_existence_property_pade_approximation_main_2 : Prop := tower_positive_condition (term_lkhxgh := (fast_growing_bounds_algebraic.Y.tower_10_pow_100 8)) (Sₜ := fast_growing_bounds_algebraic.Y.bound_predicate.top) fun {_ _ p _} e _ => uniform_over_coprime e fun a => ∀ (O : Type) [CommRing O] (j : e.W →+* O) φ x G k, compatible_lift_data p φ φ (RingHom.id O) →
  e7_structure e a j x → lift_compatibility_condition e a φ x G → IsUnit (restricted_submatrix_determinant e.H e.μ G) → ∃ (J : p_ring e) (φ₀ : _) (I : iterated_lift_data a J φ₀ k) (T : Type) (_ : CommRing T) (ψ : T →+* T)
    (i : O →+* T) (z : J.S →+* T), matrix_degree_bounded.Lift a φ₀ ∧ sc_reaches_class a J I.x ∧ compatible_lift_data p φ ψ i ∧ i.comp x = z.comp I.x ∧ i.comp j = z.comp J.j
theorem unit_lift_existence_property_pade_approximation_main_3 (w : loc_global_hypotheses) (twisted_eval_hom : p_henselian_ring_conditions) (g_inverse_lipschitz : p_henselian_dual_basis) (un : valuation_power_of_prime) (nb : proposition_param_7) (hf : unit_preservation_property_level5) : unit_lift_existence_property_pade_approximation_main_2 := almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.tower_positive_condition.up (
  inductive_step_combine_two nb <| inductive_step_combine_two hf <| base_case_30_times_one fun D 𝒞 p _ e _ h3 _ hf _ nb M countable_mv_polynomial a m O _ j φ x G k o P F u => by
  obtain ⟨-, ⟨U, x₀, n₀, q⟩, nb⟩ := nb M countable_mv_polynomial a m
  obtain ⟨y, ⟨rfl, rfl⟩, -⟩ := q O j x o.1.2 P
  obtain ⟨φ₀, l, -⟩ := id F
  obtain ⟨V, π, h1, h2, -, -, h5⟩ := (twisted_eval_hom p _ _ U (option_degree_weight w e.toLoc)).2.2.2.2.1 (restricted_submatrix_determinant e.H e.μ ((e.Φ a φ₀).map x₀))
  obtain ⟨v, rfl, -⟩ := h5 O y o.1.2 (map_commutes_with_special_element y ▸ hf _ a m O φ _ G φ₀ o.1 o.2.2.1 l F u)
  obtain ⟨J, I, π', ⟨t1, t2, sum_bounded_by_next_growth, opaque_implication_3⟩, -⟩ := (nb V _ (n₀.pull h1)).2.2 φ₀ k l (h2.imp fun _ u => u.trans (map_commutes_with_special_element π).symm)
  let := π'.toAlgebra
  have : Module.Finite V.S J.S := sum_bounded_by_next_growth
  have := o.2.1.isPrime
  obtain ⟨Q, -, q_bracket_bound, pm_identity⟩ := Ideal.exists_ideal_over_prime_of_isIntegral ((project_onto_lie_g p O).comap v) (⊥ : Ideal J.S) fun r h =>
    mem_span_singleton.2 (map_dvd_2 v (opaque_implication_3 r ⟨0, (show π' r = 0 from h).trans (mul_zero _).symm⟩))
  obtain ⟨T, _, ψ, i, z, r1, r2, -⟩ := un.1 p _ _ O π' hasDerivAt_product_scaled J.pad ((g_inverse_lipschitz p _ _ V (option_degree_weight w e.toLoc)).1 _ _ t1) φ v Q o q_bracket_bound pm_identity
  exact ⟨J, φ₀, I, T, _, ψ, i, z, l, t2 ▸ (n₀.pull h1).pull t1, r1, by rw [t2, ← RingHom.comp_assoc _ π', r2]; rfl,
    by rw [h1.pair_element, ← t1.pair_element, r2]; rfl⟩)
end almost_complex_lattice_automorphic.pade_approximation_main
