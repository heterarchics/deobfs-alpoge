import Proofs.transcendence_witness
import Proofs.subfield_lifting_tower

set_option autoImplicit false
namespace transcendence_main_conjectures.main_existence_and_tower_bounds
open MvPolynomial IntermediateField Set
open Filter hiding map
theorem coeff_of_monomial_sum_in_range (main_result_6_2 : derivation_approximation_framework.dense_implies_nonempty_extension) (sigma_tendsto_at_top : derivation_approximation_framework.omitted_set_continuity) (grw_implies : transcendence_main_conjectures.resolution_negation_characterization_transcendence_main_conjectures) (main_resolution_conclusion : transcendence_main_conjectures.trivial_intermediate_field_under_resolution_transcendence_main_conjectures) (index_to_variable : transcendence_main_conjectures.not_implies_x) (coeffs_union_of_finset : transcendence_main_conjectures.range_and_degree_bound_property_transcendence_main_conjectures) (valuation_extremality_implies_polynomial_growth_approximation : transcendence_main_conjectures.implies_approximation_transcendence_main_conjectures) : transcendence_main_conjectures.unbounded_inductive_solvability_transcendence_main_conjectures := by
  intro E R kl m C N s r κ e ξ η f ⟨poly_f, m0, pair_zero_eq_eq, hη, hf⟩
  by_contra no
  replace no := not_exists.1 no
  obtain ⟨Ω, F, L, _, _, _, _, _, _, _, _, _, _, φ, e, κ, ξ, rfl, rfl, rfl, delta_commutes_with_frac_ring_poly_relation_properties_3, bound_A_by_F, h_trans_basis⟩ := tow κ e ξ
  obtain ⟨W, χ, η, f, rfl, rfl, h_main_existence, hχ⟩ := base_iteration_existence_corollary φ κ ξ (fun o => (hη o).2) hf
  have h1 : ∀ c, φ.comp (algebraMap F L) c = χ (algebraMap F W c) := fun c => by rw [hχ]; rfl
  have cf : ∀ (σ : Type) [Fintype σ] (Q : MvPolynomial σ F), ∀ᶠ n in atTop, main_construction_polynomial_degree_height_tower n (Sum.elim (φ ∘ algebraMap F L ∘ κ) (pre (φ ∘ algebraMap F L ∘ algebraMap Ω F ∘ e) n))
      (map (φ.comp (algebraMap F L)) Q) := fun σ _ => ((coeffs_union_of_finset F L φ _ κ).2 σ).2 _ bound_A_by_F
  have lang : orbit_height_bound Ω E := by_contra fun q => by
    obtain ⟨b, hb⟩ := (grw_implies E Ω ℂ ((φ.comp (algebraMap F L)).comp (algebraMap Ω F)) e).2 delta_commutes_with_frac_ring_poly_relation_properties_3 q
    obtain ⟨n, n1, real_combined_power_bound, degree_triple⟩ := (hb.and ((kl.2 b).2.and (eventually_ge_atTop b))).exists
    exact no n (.inr (.inr (.inr ⟨b, degree_triple, by omega, by rw [real_combined_power_bound]; exact n1⟩)))
  have ind : AlgebraicIndependent F fun i => f (some i) / f none := algebraicIndependent_iff.2 fun A q => by_contra fun u => (cf _ A).exists.elim fun n c =>
    no n (.inl ⟨_, fun z => u (MvPolynomial.map_injective _ (RingHom.injective _) (z.trans (map_zero _).symm)), c, (eval_map_iff_aeval χ h1 _ (fun i => (map_div₀ χ _ _).symm) A).2 q⟩)
  have gt : GT.transcendence_basis_derivation_property F W := gt_transcendence_basis_from_algebraic_independence main_result_6_2 sigma_tendsto_at_top h_main_existence (fun o => adjoin_algebraic_of_algebraically_independent χ (Sum.forall.2 ⟨fun i => ⟨algebraMap F _ (κ i), (h1 _).symm⟩, fun i => ⟨⟨_, subset_adjoin F _ ⟨i, rfl⟩⟩, rfl⟩⟩) (hη o).1)
    ((_root_.map_ne_zero χ).1 pair_zero_eq_eq) ind m0 fun fg D G_composition o => by_contra fun q => by
      obtain ⟨n, hn⟩ := (valuation_extremality_implies_polynomial_growth_approximation F W χ _ κ s r η m (f o) _ h_main_existence bound_A_by_F (index_to_variable F W fg _ _ D G_composition inferInstance m m0 _ q)).exists
      subst hχ
      exact no n (.inr (.inl ⟨o, hn⟩))
  have one_point_to_k : ∀ i j, scaled_y0 N (φ ∘ algebraMap F L ∘ κ) (φ ∘ algebraMap F L ∘ algebraMap Ω F ∘ e) i j = φ.comp (algebraMap F L) (scaled_y0 N κ (algebraMap Ω F ∘ e) i j) := fun i j => by
    simp only [scaled_y0, map_sum, map_mul]
    rfl
  have e1 := fun i => eval_map_iff_aeval (k := F) (φ.comp (algebraMap F L)) (ψ := φ.comp (algebraMap F L)) (fun _ => rfl) _ (one_point_to_k i)
  have e2 := eval_map_iff_aeval φ (ψ := φ.comp (algebraMap F L)) (fun _ => rfl) ξ (z := φ ∘ ξ) fun _ => rfl
  have w := main_resolution_conclusion E Ω F L inferInstance lang (Submodule.span Ω (range κ)) (Submodule.fg_span (finite_range κ)) _ ξ h_trans_basis (fun P p => by
    obtain ⟨n, c⟩ := (cf _ P).exists
    obtain ⟨i, hi⟩ : ∃ i, ¬ aeval (scaled_y0 N κ (algebraMap Ω F ∘ e) i) P = 0 := not_forall.1 fun q => no n (.inr (.inr (.inl ⟨_, c, .inr ⟨mt (e2 P).1 p, fun i _ => (e1 i P).2 (q i)⟩⟩)))
    refine ⟨_, fun j => Submodule.sum_mem _ fun l _ => ?_, fun Q q => by_contra fun u => ?_, hi⟩
    · rw [mul_comm, Function.comp_apply, ← Algebra.smul_def]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩)
    · obtain ⟨n, c, l⟩ := ((cf _ Q).and (eventually_ge_atTop i)).exists
      exact no n (.inr (.inr (.inl ⟨_, c, .inl ⟨(e2 Q).2 q, i, l, mt (e1 i Q).1 u⟩⟩)))) W gt
  obtain ⟨c, hc⟩ := IntermediateField.mem_bot.1 (w.le (f (some ⟨0, poly_f⟩) / f none).2)
  have : algebraMap F W c = f (some ⟨0, poly_f⟩) / f none := Subtype.ext hc
  exact ind.transcendental ⟨0, poly_f⟩ (this ▸ isAlgebraic_algebraMap c : IsAlgebraic F (f (some ⟨0, poly_f⟩) / f none))
end transcendence_main_conjectures.main_existence_and_tower_bounds
