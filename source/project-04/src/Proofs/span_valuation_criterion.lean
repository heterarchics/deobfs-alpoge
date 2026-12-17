import Proofs.derivation_filtration
import Proofs.reduction_map_determinant_transfer
import Proofs.char_zero_valuation_subring
import Proofs.frobenius_transfer_monomial
import Proofs.transcendence_span_submodule
set_option autoImplicit false

namespace derivation_approximation_framework.adjoin_approximation_transfer
open IntermediateField GT reduction_valuation_roth transcendence_bounded_freeness.dual_pair_separation.J Submodule Set Filter
open transcendence_bounded_freeness.dual_pair_separation (dual_pair_separation p_basis_structure approximation_transfer_3 residue_field_of_W reduction_mod_W CompatibleResidueMapClass map_stab)
open transcendence_bounded_freeness.char_zero_reduction_valuation (good_ring def_bounded_approximation_arrays_2 GoodValuationFamily full_closure_structure_instance reduction_preserves_trace_and_discriminant_foundations_2)
open transcendence_bounded_freeness.char_zero_reduction_valuation.residue_ring_homomorphism (residue_coeq norm_one_residue_norm_map)
open derivation_approximation_framework.reduction_mod_ideal_transfer (m_theorem derivation_wronskian_property_transfer nz reduction_maps_element_into_image)
open special_subvariety_dynamical_conjectures (dual_algebraic_closure_Q)

theorem valuation_mul_product {K σ : Type} [Field K] [Fintype σ] {W : ValuationSubring K} {a ν : K} {Z : σ → K} (ha : a ∈ W) (hν : ν ∈ W) (morphism_evaluation_at_points : ∀ i, Z i ∈ W) (s : ℕ) (α : σ → ℕ) :
    reduction_mod_W W (a ^ s * (∏ i, Z i ^ α i) * ν) = reduction_mod_W W a ^ s * (∏ i, reduction_mod_W W (Z i) ^ α i) * reduction_mod_W W ν := by
  have e := (congrArg (reduction_mod_W W) (co ⟨a, ha⟩ ⟨ν, hν⟩ (fun i => ⟨Z i, morphism_evaluation_at_points i⟩) s α)).symm.trans (residue_coeq _)
  simp only [map_mul, map_pow, map_prod, ← residue_coeq] at e
  exact e

theorem span_extension_criterion_span_transcendence_basis_valuation {W : def_bounded_approximation_arrays_2 dual_algebraic_closure_Q} (red : GoodValuationFamily W) {E K σ ι : Type} [Field E] [Field K] [Algebra dual_algebraic_closure_Q E] [Algebra dual_algebraic_closure_Q K] [good_ring dual_algebraic_closure_Q E] [good_ring dual_algebraic_closure_Q K] [Algebra E K]
    [IsScalarTower dual_algebraic_closure_Q E K] [Fintype σ] [DecidableEq σ] [Finite ι] {z : σ → E} {D₀ : σ → Derivation dual_algebraic_closure_Q E E} {D : σ → Derivation dual_algebraic_closure_Q K K} (f₀ : tangent_space_structure z D₀)
    (f : tangent_space_structure (algebraMap E K ∘ z) D) {μ : ι → K} (top : span E (range μ) = ⊤) {ω : K} (omega_ne_zero_x : ω ≠ 0) {s : ℕ} (s0 : 0 < s) {G H M : Submodule dual_algebraic_closure_Q K} (quadratic_form_expr : M.FG)
    (kernel_induced_distance : transcendence_bounded_freeness.char_zero_reduction_valuation.good_function_structure_probabilistic_independence_bounds W (algebraMap E K ∘ z) s G {1} (fun _ => H) M) (hH : ω ∈ H)
    (hG : ∀ α : σ → ℕ, (∀ i, α i ≤ s) → ∀ o : Option ι, ω ^ s * (∏ i, algebraMap E K (z i) ^ α i) * o.elim 1 μ ∈ G) : span E (M : Set K) = ⊤ := by
  have : good_ring dual_algebraic_closure_Q dual_algebraic_closure_Q := m_theorem (fg_top_iff.2 inferInstance)
  obtain ⟨large_exponent_constant, -, degree_formula_local_embedding_approximation, unit_shift_lemma⟩ := full_closure_structure_instance W red E K
  have e0 : ∃ᶠ p in approximation_transfer_3, p.Prime ∧ p ≡ 1 [MOD s] := frequently_inf_principal.2 ((Nat.frequently_atTop_modEq_one s0.ne').mono fun _ a => ⟨a.1, a⟩)
  obtain ⟨p, ⟨pp, p1⟩, ⟨⟨o⟩, -⟩, ⟨⟨o₁⟩, _, _⟩, ⟨⟨o₂⟩, -⟩, q_bracket_bound, pm_identity, ev_negation_identity, four_arg_typed_product, field_extension_rational_function_closure, m1, n1, double_poly_map, implication_chain⟩ := (e0.and_eventually (large_exponent_constant.and ((full_closure_structure_instance W red dual_algebraic_closure_Q K).1.and ((full_closure_structure_instance W red dual_algebraic_closure_Q E).1.and
    ((degree_formula_local_embedding_approximation _ (finite_range μ)).and ((unit_shift_lemma _ _ (fg_span (finite_range μ)) (fg_scalar_tower_transfer quadratic_form_expr)).1.and (((reduction_preserves_trace_and_discriminant_foundations_2 W red E E).2 σ z D₀ (derivation_wronskian_property_transfer f₀)).and (((reduction_preserves_trace_and_discriminant_foundations_2 W red K K).2 σ _ D (derivation_wronskian_property_transfer f)).and
      (Eventually.and kernel_induced_distance ((red.mem K ω).and ((nz red omega_ne_zero_x).and ((eventually_all.2 fun i => red.mem K (algebraMap E K (z i))).and
        (eventually_all.2 fun i => red.mem K (μ i)))))))))))))).exists
  obtain ⟨j, hj⟩ : ∃ j, p = s * (j + 1) + 1 := by
    obtain ⟨j, hj⟩ := (Nat.modEq_iff_dvd' pp.one_le).1 p1.symm
    have := pp.two_le
    rcases j with _ | j
    · omega
    · exact ⟨j, by omega⟩
  obtain ⟨obtain_result_7, h_witness_58, -⟩ := ev_negation_identity
  obtain ⟨D', fr', -⟩ := four_arg_typed_product
  obtain ⟨C₀, c₀⟩ := transcendence_bounded_freeness.dual_pair_separation.existence_of_constant_main _ _ _ σ _ obtain_result_7 pp h_witness_58
  obtain ⟨C, c⟩ := transcendence_bounded_freeness.dual_pair_separation.existence_of_constant_main _ _ _ σ _ D' pp fr'
  refine top_le_iff.1 (top.ge.trans (pm_identity.2.2 (le_top.trans (bound_span (reduction_mod_W (W E p) ∘ z) (reduction_mod_W (W K p) ∘ μ) C c₀.gen c.lin
    ⟨_, (c.mon fun _ => ⟨p - 1, Nat.sub_lt pp.pos one_pos⟩).trans (if_pos fun _ => Nat.sub_add_cancel pp.one_le)⟩ ?_
      (c := (reduction_mod_W (W K p) ω ^ s) ^ (j + 1) * reduction_mod_W (W K p) ω) (mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ n1)) n1) _ fun α i => ?_))))
  · rw [range_comp, ← q_bracket_bound.1, top]
    intro x _
    obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective (R := W K p) x
    exact subset_span ⟨a, trivial, residue_coeq a⟩
  have hb : ∀ α : σ → ℕ, (∀ i, α i ≤ s) → ∀ u : Option ι, u.elim 1 μ ∈ W K p →
      reduction_mod_W (W K p) ω ^ s * (∏ i, reduction_mod_W (W K p) (algebraMap E K (z i)) ^ α i) * reduction_mod_W (W K p) (u.elim 1 μ) ∈ map_stab (W dual_algebraic_closure_Q p) (W K p) G := fun α l u q => by
    rw [← valuation_mul_product m1 q double_poly_map]
    exact reduction_maps_element_into_image (hG α l u)
  have x := field_extension_rational_function_closure C c (j + 1) 1 (Finset.mem_singleton_self _) hj _ (Submodule.mul_mem_mul (sum_product_algebra_identity (map_stab (W dual_algebraic_closure_Q p) (W K p) G) (reduction_mod_W (W K p) ω ^ s) (reduction_mod_W (W K p) (μ i))
    (fun i => reduction_mod_W (W K p) (algebraMap E K (z i))) s (fun α l => by rw [← norm_one_residue_norm_map (W := W K p)]; exact hb α l none (one_mem _)) (fun α l => hb α l (some i) (implication_chain i)) j (fun i => α i)
    fun i => Nat.le_of_lt_succ ((α i).2.trans_eq hj)) (reduction_maps_element_into_image (W := W dual_algebraic_closure_Q p) (W' := W K p) hH))
  refine subset_span (image_mono subset_span (mem_of_eq_of_mem (congrArg C ?_) x))
  rw [Finset.prod_congr rfl fun j _ => congrArg (· ^ (α j).1)
    (show algebraMap (residue_field_of_W (W E p)) (residue_field_of_W (W K p)) ((reduction_mod_W (W E p) ∘ z) j) = reduction_mod_W (W K p) (algebraMap E K (z j)) from o.monomial_X_mul_ball_containment.2 _), Function.comp_apply]
  ring

theorem spanning_set_from_cardinality_bound_main (lim : derivation_approximation_framework.degree_preservation_embedding) (rel : derivation_approximation_framework.multivariate_polynomial_vanishing_condition) (tag_of : derivation_approximation_framework.uniform_bounded_property) (lifted_char_poly_eval : derivation_approximation_framework.implies_full_data) : derivation_approximation_framework.spanning_set_from_cardinality_bound := by
  intro k K _ _ _ _ exponential_growth_bound_height_bound_thue_siegel σ _ _ z D f _ monotone_in_g_independence_valuation m g degree_bound_s kernel_induced_distance
  classical
  let _ : Algebra dual_algebraic_closure_Q K := ((algebraMap k K).comp (algebraMap dual_algebraic_closure_Q k)).toAlgebra
  have : IsScalarTower dual_algebraic_closure_Q k K := .of_algebraMap_eq fun _ => rfl
  obtain ⟨τ, _, t, monomial_eval_polynomial_representation_degree⟩ := basis_2 monotone_in_g_independence_valuation
  obtain ⟨lift_to_zmod_p_pow, factorial_bound_le⟩ := derivation_approximation_framework.adjoin_approximation_transfer.sub_2 f.tb
  have := f.fin
  have : IsScalarTower dual_algebraic_closure_Q (adjoin k (range z)) K := .of_algebraMap_eq fun _ => rfl
  have h_finitely_generated_2 : field_extension_finitely_generated dual_algebraic_closure_Q (adjoin k (range z)) := field_extension_finitely_generated.trans monotone_in_g_independence_valuation lift_to_zmod_p_pow
  have fK' : field_extension_finitely_generated dual_algebraic_closure_Q K := field_extension_finitely_generated.trans monotone_in_g_independence_valuation exponential_growth_bound_height_bound_thue_siegel
  have := m_theorem h_finitely_generated_2
  have := m_theorem fK'
  obtain ⟨Z, h_basis_4, derivation_pair_in_closure, total_scale⟩ : ∃ Z : τ ⊕ σ → adjoin k (range z), IsTranscendenceBasis dual_algebraic_closure_Q Z ∧ (∀ i, algebraMap _ K (Z (.inl i)) = algebraMap k K (t i)) ∧
      (algebraMap _ K ∘ Z) ∘ Function.Embedding.inr = z := ⟨_, transcendence_basis_glue monomial_eval_polynomial_representation_degree factorial_bound_le, fun _ => rfl, rfl⟩
  obtain ⟨D₀, f₀, -⟩ := (lifted_char_poly_eval dual_algebraic_closure_Q _ h_finitely_generated_2 _ Z h_basis_4).1
  obtain ⟨D₁, f₁, -⟩ := (lifted_char_poly_eval dual_algebraic_closure_Q K fK' _ (algebraMap _ K ∘ Z) (by
    rw [show algebraMap _ K ∘ Z = Sum.elim (algebraMap k K ∘ t) z from funext (Sum.forall.2 ⟨derivation_pair_in_closure, congrFun total_scale⟩)]
    exact transcendence_basis_glue monomial_eval_polynomial_representation_degree f.tb)).1
  have r := (rel dual_algebraic_closure_Q k K _ σ _ D₁ D Function.Embedding.inr f₁ (by rw [total_scale]; exact f) (Sum.forall.2 ⟨fun i _ => ⟨_, (derivation_pair_in_closure i).symm⟩, fun i n => (n ⟨i, rfl⟩).elim⟩)).2
  obtain ⟨n, ⟨b⟩⟩ : ∃ n, Nonempty (Module.Basis (Fin n) (adjoin k (range z)) K) := ⟨_, ⟨Module.finBasis _ _⟩⟩
  obtain ⟨d, d0, l, hl⟩ := tag_of k K σ _ z b fun i => f.tb.isAlgebraic_field.isAlgebraic _
  obtain ⟨W, red⟩ := transcendence_bounded_freeness.char_zero_reduction_valuation.char_zero_algebraic_extension (k := dual_algebraic_closure_Q)
  obtain ⟨M, quadratic_form_expr, ceil_ratio_k, -, lm⟩ := lim W red K _ (algebraMap _ K ∘ Z) (l + 1) 1 (span dual_algebraic_closure_Q (range fun q : (τ ⊕ σ → Fin (l + 2)) × Option (Fin n) =>
    (g ^ (Fintype.card σ + 1)) ^ (l + 1) * (∏ i, algebraMap _ K (Z i) ^ (q.1 i).1) * q.2.elim 1 fun i => d * b i)) _ l.succ_pos (fg_span (finite_range _))
      (fg_span_singleton (g ^ (Fintype.card σ + 1))) D₁ f₁
  refine top_le_iff.1 ((span_extension_criterion_span_transcendence_basis_valuation red f₀ f₁ (span_scaled_basis_is_top b d0) (pow_ne_zero _ degree_bound_s) l.succ_pos quadratic_form_expr ceil_ratio_k (mem_span_singleton_self _)
    fun α a o => subset_span ⟨(fun i => ⟨α i, Nat.lt_succ_of_le (a i)⟩, o), rfl⟩).ge.trans (span_mono fun x max_valuation => pred_intersection_iff.2 fun O o => ?_))
  have o' : derivation_on_ideal_derivation_extension_algebraic dual_algebraic_closure_Q O := o.val_tendsto_inf
  have h1 := height_one_le_derivation_approximation_framework z O
  have w : cone_small_valuation D₁ O ((Fintype.card σ + 1) * m) (g ^ (Fintype.card σ + 1)) ((ht z O)⁻¹ ^ (Fintype.card σ + 1)) := ((r O o _ _ _).2 (kernel_induced_distance O o)).pow _
  have hG := (span_le (p := pred_submodule D₁ ((l + 1) * ((Fintype.card σ + 1) * m)) (ht z O)⁻¹ dual_algebraic_closure_Q o'.2)).2 (range_subset_iff.2 fun q : (τ ⊕ σ → Fin (l + 2)) × Option (Fin n) =>
    show cone_small_valuation D₁ O _ ((g ^ (Fintype.card σ + 1)) ^ (l + 1) * (∏ i, algebraMap _ K (Z i) ^ (q.1 i).1) * q.2.elim 1 fun i => d * b i) _ by
      rw [mul_assoc, mul_comm (_ ^ (l + 1))]
      refine (w.pow (l + 1)).smul ?_
      simp only [map_mul, map_prod, map_pow]
      refine scaled_tau_function h1 (Z := fun i => O.valuation (algebraMap _ K (Z i))) (fun i => (congrArg _ (derivation_pair_in_closure i)).trans_le ((O.valuation_le_one_iff _).2 (o.2 _)))
        (fun i => (congrArg _ (congrFun total_scale i)).trans_le (valuation_le_height z O i)) ?_ fun i => Nat.le_of_lt_succ (q.1 i).2
      rcases q.2 with _ | i
      · exact (map_one _).trans_le (one_le_pow₀ h1)
      · exact ((map_mul _ _ _).trans_le (mul_le_mul' le_rfl (valuation_le_height b O i))).trans (hl O o.2))
  refine (r O o _ _ _).1 ((lm O o' ((Fintype.card σ + 1) * m) 1 one_ne_zero ?_ x max_valuation).mono (map_one _).le)
  rw [map_one, one_pow, one_pow, one_mul]
  rcases h1.lt_or_eq with h | h
  · exact .inl ⟨_, inv_lt_one_of_one_lt₀ h, fun y q => hG q⟩
  refine .inr ⟨fun y q => cone_small_valuation.mono (hG q) (inv_le_one_of_one_le₀ h1), fun y q => (span_le (p := pred_submodule D₁ _ 1 dual_algebraic_closure_Q o'.2)).2 (singleton_subset_iff.2 ?_) q⟩
  have u : cone_small_valuation D O 1 1 1 := ⟨z, fun i => (O.valuation_le_one_iff _).1 ((valuation_le_height z O i).trans h.ge), by
    rw [show wronskian_det_derivation_valuation_bounds_6 D z = 1 from (congrArg Matrix.det (Matrix.ext fun a c => (f.dual a c).trans Matrix.one_apply.symm)).trans Matrix.det_one]
    simp⟩
  have v := w.mul ((r O o _ _ _).2 u)
  rw [mul_one, mul_one, ← h, inv_one, one_pow] at v
  exact v
end derivation_approximation_framework.adjoin_approximation_transfer
