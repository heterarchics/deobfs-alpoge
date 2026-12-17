import Proofs.proportional_ratio_properties
import Proofs.transcendence_degree_rank_bound
import Proofs.rational_span_characterization

set_option autoImplicit false
noncomputable section
namespace automorphic_transfer_framework.function_class_existence
open MvPolynomial Filter theta_series_lie_algebra
open Matrix hiding vec
open matrix_quadratic_form_bounds (valid_params_probabilistic_independence_bounds triplet_structure ex)
open matrix_quadratic_form_bounds.F (algebraic_closure_Q_in_C)

section
variable {κ κ' ι ι' : Type} {K : Subfield ℂ} {x : κ → ℂ} {x' : κ' → ℂ} {y : ι → ℂ}
theorem valuation_monotone_under_scaling (n' : x' ≠ 0) : pair_action_identity K x ≤ pair_action_identity K (mk_indexed_function x x') := by
  obtain ⟨o, h⟩ := Function.ne_iff.1 n'
  refine sup_le le_sup_left (Subfield.closure_le.2 ?_)
  rintro _ ⟨c₀, c, rfl⟩
  have := ratio_in_multiplicative_set K (mk_indexed_function x x') (c₀, o) (c, o)
  rwa [pairwise_product_ratio_factors, div_self h, mul_one] at this
theorem valuation_ratio_membership_proportionality_valuation_and_cocycle_theory (n : x ≠ 0) (n' : x' ≠ 0) (h : ∀ c₀ c, y c / y c₀ ∈ pair_action_identity K x) (c₀ c) :
    mk_indexed_function y x' c / mk_indexed_function y x' c₀ ∈ pair_action_identity K (mk_indexed_function x x') := by
  obtain ⟨o, ho⟩ := Function.ne_iff.1 n
  have := ratio_in_multiplicative_set K (mk_indexed_function x x') (o, c₀.2) (o, c.2)
  rw [pairwise_product_ratio_factors, div_self ho, one_mul] at this
  rw [pairwise_product_ratio_factors]
  exact mul_mem (valuation_monotone_under_scaling n' (h _ _)) this
theorem matroid_rank_union_formula (R : vanishing_limit_property) [Fintype κ] [Fintype ι] [IsAlgClosed K] {n : ℕ} {t : Fin n → ℂ} (matrix_right_inverse : AlgebraicIndependent ℚ t)
    (pair_four_eq_neg_2 : ∀ j, t j ∈ K) (K_difference_in_span : ∀ s ∈ K, IsAlgebraic (Subfield.closure (Set.range t)) s) (x0 : x ≠ 0) (y0_in_domain_X : y ≠ 0)
    (h1 : ∀ j, t j ∈ pair_action_identity algebraic_closure_Q_in_C x) (h2 : ∀ E c₀ c, y c / y c₀ ∈ pair_action_identity E x)
    (h3 : ∀ E, (∀ j, t j ∈ E) → ∀ c₀ c, x c / x c₀ ∈ pair_action_identity E y) : rank_in_subset algebraic_closure_Q_in_C x = rank_in_subset K y + n := by
  have t0 : (fun o : Option (Fin n) => o.elim 1 t) ≠ 0 := fun e => one_ne_zero (congrFun e none)
  have monomial_product_foundations : ∀ E : Subfield ℂ, (∀ j, t j ∈ E) → ∀ o o' : Option (Fin n), (o.elim 1 t / o'.elim 1 t : ℂ) ∈ E :=
    fun E hE o o' => div_mem (by cases o; exacts [one_mem E, hE _]) (by cases o'; exacts [one_mem E, hE _])
  generalize hK₀ : pair_action_identity algebraic_closure_Q_in_C (fun o : Option (Fin n) => o.elim 1 t) = K₀
  have kappa_witness : ∀ j, t j ∈ K₀ := fun j => by
    have := ratio_in_multiplicative_set algebraic_closure_Q_in_C (fun o : Option (Fin n) => o.elim 1 t) none (some j)
    rw [hK₀] at this; simpa using this
  have weight_le_of_val_zero_le : K₀ ≤ K := by
    rw [← hK₀]
    exact sup_le (algebraic_closure_le_intermediate K) (Subfield.closure_le.2 (by rintro _ ⟨o, o', rfl⟩; exact monomial_product_foundations K pair_four_eq_neg_2 _ _))
  have r1 := (R _ _ algebraic_closure_Q_in_C _ _ t0 x0).2.1
  have r2 := (R _ _ algebraic_closure_Q_in_C _ _ x0 t0).2.2.1.1 fun o o' => element_of_subfield_is_algebraic (monomial_product_foundations _ h1 _ _)
  have minimum_exponential_sum_implies_zero_derivative := valuation_inequality_under_relation R x0 y0_in_domain_X fun i i' => element_of_subfield_is_algebraic (h2 K₀ i i')
  have fin24_to_fin4_integer_table := valuation_inequality_under_relation R y0_in_domain_X x0 fun i i' => element_of_subfield_is_algebraic (h3 K₀ kappa_witness i i')
  have etale_lifting_2 := ((R _ _ K₀ _ _ y0_in_domain_X y0_in_domain_X).2.2.2 K weight_le_of_val_zero_le).2 fun s hs =>
    is_algebraic_monotone_subfield (Subfield.closure_le.2 (Set.range_subset_iff.2 kappa_witness)) (K_difference_in_span s hs)
  rw [bounded_complexity_by_dimension R matrix_right_inverse, hK₀] at r1
  omega
theorem ultrafilter_eval_zero_equivalence {α : ι → ι' →₀ ℕ} {N k : ℕ} (hN : ∀ i, (α i).degree = N) (π : ι' → κ) {t : ι' → ℂ} (ht : ∀ i, t i ∈ K)
    {𝒰 : Ultrafilter ℕ} {u : ℕ → κ → ℂ} {v : ℕ → κ' → ℂ} {c c'} (h : limit_point_condition K 𝒰 (fun m => Sum.elim (fun i => u m i / u m c)
      fun i => v m i / v m c') (Sum.elim (fun i => x i / x c) fun i => x' i / x' c'))
    (ev : ∀ᶠ m in (𝒰 : Filter ℕ), u m c ≠ 0 ∧ v m c' ≠ 0) (h0 : x c ≠ 0) (k_nonneg : x' c' ≠ 0) {P : MvPolynomial (ι × κ') ℂ}
    (hP : P.IsHomogeneous k) (o : Over K P) : eval (mk_indexed_function (monomial_two_var α fun i => x (π i) * t i) x') P = 0 ↔
      ∀ᶠ m in (𝒰 : Filter ℕ), eval (mk_indexed_function (monomial_two_var α fun i => u m (π i) * t i) (v m)) P = 0 := by
  have e : ∀ (x : κ → ℂ) (y : κ' → ℂ), x c ≠ 0 → y c' ≠ 0 → (eval (mk_indexed_function (monomial_two_var α fun i => x (π i) * t i) y) P = 0 ↔
      eval (mk_indexed_function (monomial_two_var α fun i => x (π i) / x c * t i) fun i => y i / y c') P = 0) := fun x y a b =>
    relation_at_zero (θ := id) (K := Set.univ) ⟨k, P, hP, fun _ => trivial, rfl⟩ (pairwise_product_proportional_proportionality_valuation_and_cocycle_theory (weighted_degree_preservation hN ⟨x c, a, funext fun i => by
      rw [Pi.smul_apply, smul_eq_mul, ← mul_assoc, mul_div_cancel₀ _ a]⟩) (normalize_proportional b))
  have := h.bind_2 (fun i : ι × κ' => bind₁ (fun j => X (.inl (π j)) * C (t j)) (monomial (α i.1) 1) * X (.inr i.2))
    (fun i => (over_bind1 (over_subfield_iff_liftable.2 ⟨monomial (α i.1) 1, by simp⟩) _ fun j => (over_X K _).mul (over_C (ht j))).mul
      (over_X K _)) P o
  simp only [map_mul, eval_bind_eval, eval_X, eval_C, ← eval_monomial_component α, Sum.elim_inl, Sum.elim_inr] at this
  exact (e x x' h0 k_nonneg).trans (this.trans (eventually_congr (ev.mono fun m y => (e _ _ y.1 y.2).symm)))
end

theorem valuation_ratio_transfer_between_domains (a : main_hypotheses_bundle_automorphic_transfer_framework_3) {g r M n k : ℕ} {c 𝒯} (hg : good_function_structure_probabilistic_independence_bounds g M c 𝒯) {𝔲 : theta_series_lie_algebra.Sub r} {h_sub : theta_series_lie_algebra.Sub (r + n)} (D : theta_series_lie_algebra.cell_lifting_data g r M 𝔲)
    (D' : theta_series_lie_algebra.cell_lifting_data g (r + n) M h_sub) (hu : ∀ S', S' ∈ h_sub ↔ ∃ S ∈ 𝔲, S' = (zero_linear_map r n)ᵀ * S * zero_linear_map r n) {κ w : Fin n → ℂ}
    (hw : ∀ j, ex (w j / 2) = κ j + k) {T : triplet_structure (g + r)} (hT : T ∈ extended_siegel_domain g r) (hX : pair_shift T w ∈ extended_siegel_domain g (r + n)) :
    (∀ j, κ j ∈ pair_action_identity algebraic_closure_Q_in_C (D'.θ (pair_shift T w))) ∧ ∀ E, (∀ i i', D.θ T i' / D.θ T i ∈ pair_action_identity E (D'.θ (pair_shift T w))) ∧
      ((∀ j, κ j ∈ E) → ∀ i i', D'.θ (pair_shift T w) i' / D'.θ (pair_shift T w) i ∈ pair_action_identity E (D.θ T)) := by
  choose ρ hρ using restrict_to_castAdd_range (r := r) (n := n)
  choose ι division_algebra_bound ι2 using evaluation_map_disjoint_extension (r := r) n
  obtain ⟨c₀, h₀⟩ := ((a.b.ps_val_galois g r M c 𝒯 hg).off T hT).2 none
  refine ⟨fun j => ?_, fun E => ⟨fun i i' => ?_, fun hE i i' => ?_⟩⟩
  · let o : optional_ordered_pair (r + n) := some ⟨(Fin.natAdd r j, Fin.natAdd r j), le_rfl⟩
    have v1 : ∀ i, fin_enum_to_poly_ring o (Fin.castAdd n i) = fin_enum_to_poly_ring none i := fun i => by simp [o, fin_enum_to_poly_ring, castAdd_ne_natAdd_theta_series_lie_algebra]
    have := ratio_of_evaluations_in_subfield D' algebraic_closure_Q_in_C hX (β := Finsupp.single (o, c₀) 1) (β' := Finsupp.single (none, c₀) 1)
      ⟨by simp, fun S' hS' => by
        obtain ⟨S, -, rfl⟩ := (hu S').1 hS'
        rw [Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp), quadratic_form_A_transpose_S_A (embedding_matrix_entry n), quadratic_form_A_transpose_S_A (embedding_matrix_entry n)]
        simp only [v1]; rfl⟩
    simp only [basis_product, Finsupp.prod_single_index, pow_zero, pow_one] at this
    rw [co_extension_product_formula a.l a.b.hB1 hT _ v1, co_extension_product_formula a.l a.b.hB1 hT _ (o₁ := none) (fun _ => rfl), mul_div_mul_left _ _ h₀,
      Finset.prod_eq_single j (fun j' _ h => by simp [o, fin_enum_to_poly_ring, h, ex]) (by simp)] at this
    have e1 : fin_enum_to_poly_ring o (Fin.natAdd r j) = 1 := by simp [o, fin_enum_to_poly_ring]
    simp only [e1, Rat.cast_one, one_mul, mul_one, hw] at this
    simp only [fin_enum_to_poly_ring, Option.elim, Rat.cast_zero, zero_mul, zero_div, ex, mul_zero, Complex.exp_zero,
      Finset.prod_const_one, div_one] at this
    simpa using sub_mem this (natCast_mem _ k)
  · have := ratio_of_evaluations_in_subfield D' E hX (relation_preserved_under_map_domain (fun x => (ι x.1, x.2)) (fun S' hS' => by
      obtain ⟨S, hS, rfl⟩ := (hu S').1 hS'
      exact ⟨S, hS, fun x => by rw [quadratic_form_A_transpose_S_A (embedding_matrix_entry n)]; simp only [division_algebra_bound]⟩) (D.hom i' i))
    have e : ∀ x : coefficient_sum_type g r M, co M (pair_shift T w) (ι x.1, x.2) = co M T x := fun x => by
      rw [co_extension_product_formula a.l a.b.hB1 hT _ (division_algebra_bound x.1)]; simp [ι2, ex]
    simp only [map_castSucc, e] at this
    exact this
  · have := ratio_of_evaluations_in_subfield D E hT (relation_preserved_under_map_domain (fun x => (ρ x.1, x.2)) (fun S hS =>
      ⟨_, (hu _).2 ⟨S, hS, rfl⟩, fun x => by rw [quadratic_form_A_transpose_S_A (embedding_matrix_entry n)]; simp only [hρ]⟩) (D'.hom i' i))
    have e : co M (pair_shift T w) = fun x => co M T (ρ x.1, x.2) * _ := funext fun x => co_extension_product_formula a.l a.b.hB1 hT _ (hρ x.1) x.2
    have gamma_def : ∀ β, basis_product (fun x : coefficient_sum_type g (r + n) M => ∏ j, ex ((fin_enum_to_poly_ring x.1 (Fin.natAdd r j) : ℂ) *
        (w j * fin_enum_to_poly_ring x.1 (Fin.natAdd r j)) / 2)) β ∈ pair_action_identity E (D.θ T) := fun β =>
      prod_mem fun x _ => pow_mem ((le_sup_left : _ ≤ pair_action_identity E _) (prod_mem fun j _ => by
        rcases binary_valued_entries x.1 (Fin.natAdd r j) with h | h
        · simp [h, ex]
        · simp only [h, Rat.cast_one, one_mul, mul_one, hw]; exact add_mem (hE j) (natCast_mem E k))) _
    simp only [map_castSucc] at this
    change basis_product _ _ / basis_product _ _ ∈ _
    rw [e, monomial_pointwise_product, monomial_pointwise_product, mul_div_mul_comm]
    exact mul_mem this (div_mem (gamma_def _) (gamma_def _))

theorem homomorphism_from_structured_data (a : main_hypotheses_bundle_automorphic_transfer_framework_3) (x : full_theorem_hypotheses) (y : auxiliary_hypotheses_bundle_automorphic_transfer_framework) : theorem_main_3_statement := by
  intro l1 _ _ al S g
  refine chain_threshold_structure.mono (chain_threshold_structure.tower_le_prod (a.b.base_data_prop g) (chain_threshold_structure.tower_le_prod (a.b.sym_sub_nonempty g) (chain_threshold_structure.tower_le_prod (a.emb g) (al g)))) ?_
  rintro M M0 ⟨⟨c, 𝒯, hg⟩, mu, em, al⟩ ad_J_is_idempotent_cubed f ⟨r, 𝔲, D, B⟩ n κ K matrix_right_inverse matrix_left_inverse pair_four_eq_neg_2 K_difference_in_span
  have mul_e2_eq_self := ((S.C B.D).base M M0 ad_J_is_idempotent_cubed).1
  let φ : neighborhood_structure r ℚ →ₗ[ℚ] neighborhood_structure (r + n) ℚ :=
    { toFun := fun S => (zero_linear_map r n)ᵀ * S * zero_linear_map r n
      map_add' := fun _ _ => by rw [Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun _ _ => by simp }
  have hu : ∀ S', S' ∈ 𝔲.map φ ↔ ∃ S ∈ 𝔲, S' = (zero_linear_map r n)ᵀ * S * zero_linear_map r n := fun S' =>
    ⟨fun ⟨S, a, e⟩ => ⟨S, a, e.symm⟩, fun ⟨S, a, e⟩ => ⟨S, a, e.symm⟩⟩
  have fr := (Submodule.equivMapOfInjective φ (fun S S' e => (A_A_transpose_S_A_A_transpose_eq_S (embedding_matrix_entry n) S).symm.trans
    ((congrArg (zero_linear_map r n * · * (zero_linear_map r n)ᵀ) e).trans (A_A_transpose_S_A_A_transpose_eq_S (embedding_matrix_entry n) S'))) 𝔲).finrank_eq
  generalize 𝔲.map φ = h_sub at hu fr
  obtain ⟨D'⟩ := mu (r + n) h_sub fun S' h => by
    obtain ⟨S, h', rfl⟩ := (hu S').1 h
    rw [Matrix.IsSymm, transpose_mul, transpose_mul, transpose_transpose, (D.symm S h').eq, Matrix.mul_assoc]
  have hw : ∀ (k : ℕ) j, ∃ w, ex (w / 2) = κ j + k := fun k j => by
    have h0 : κ j + k ≠ 0 := fun h => matrix_right_inverse.transcendental j (by
      rw [eq_neg_of_add_eq_zero_left h]; exact (isAlgebraic_nat k).neg)
    refine ⟨Complex.log (κ j + k) / (Real.pi * Complex.I), ?_⟩
    have : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    rw [ex, ← Complex.exp_log h0, Complex.exp_log h0]
    convert Complex.exp_log h0 using 2
    field_simp
  choose w hw using hw
  obtain ⟨e1, e2⟩ := em r 𝔲 D n _ D' κ hu matrix_right_inverse K w matrix_left_inverse pair_four_eq_neg_2 K_difference_in_span hw
  choose π τ h_pre h_map_ring_hom_eq using e1
  refine ⟨⟨r + n, h_sub, D', B⟩, fun k p => (pair_shift p.1 (w k), p.2), fun p hp => ?_, fun 𝒰 p hp => ?_⟩
  · have sd : ∀ r 𝔲 (D : theta_series_lie_algebra.cell_lifting_data g r M 𝔲), ∀ p ∈ B.X r, (f ⟨r, 𝔲, D, B⟩).closure_transfer_across_spans.sd p + Module.finrank ℚ 𝔲 + matrix_quadratic_form_bounds.sd (delta_i p.1) =
        product_height (combined_lie_algebra 𝔲 p.1) p.1 + B.E.sd (B.shifted_value p) := fun r 𝔲 D p hp =>
      let L := (l1 g r B).1 𝔲 D.symm p hp
      (congrArg (· + _) (al r 𝔲 D ad_J_is_idempotent_cubed B _ _ _ mul_e2_eq_self _ p (((l1 g r B).2 _ p).1 L.1).1 le_sup_right).2).trans L.2.2.2
    have ar : ∀ {s s' u t m m' e : ℕ}, s + u + t = m + e → s' + u + t = m' + e →
        (m' ≤ m + n → s' ≤ s + n) ∧ (m + n ≤ m' → s + n ≤ s') := by omega
    have s2 := fun k => ar (sd r 𝔲 D p hp) (by
      have t : delta_i (pair_shift p.1 (w k)) = delta_i p.1 :=
        (add_symmetric_preserves_properties a.l (pull_transforms_invariants a.l _ hp.1).1 (isSymm_diagonal _)).2.1.trans (pull_transforms_invariants a.l _ hp.1).2.1
      have := sd _ _ D' (pair_shift p.1 (w k), p.2) ⟨(h_map_ring_hom_eq k _ hp.1).1, hp.2⟩
      rwa [← fr, augmented_filter_structure.shifted_value, t] at this)
    obtain ⟨g_inverse_lipschitz, k, eventually_property_c_at_top⟩ := e2 _ hp.1
    refine ⟨fun k => ⟨⟨(h_map_ring_hom_eq k _ hp.1).1, hp.2⟩, ?_, (s2 k).1 (g_inverse_lipschitz k).2⟩, k, ((s2 k).1 (g_inverse_lipschitz k).2).antisymm ((s2 k).2 eventually_property_c_at_top)⟩
    obtain ⟨u1, double_submodule_via_product⟩ := valuation_ratio_transfer_between_domains a hg D D' hu (hw k) hp.1 (h_map_ring_hom_eq k _ hp.1).1
    have n1 := D.spectrum_ncard hp.1
    have shift_two := D'.spectrum_ncard (h_map_ring_hom_eq k _ hp.1).1
    have degree_triple := mul_e2_eq_self.model.ne _ hp.2
    exact matroid_rank_union_formula a.k.hRK matrix_right_inverse pair_four_eq_neg_2 K_difference_in_span (product_nonzero_if_factors_nonzero shift_two degree_triple) (product_nonzero_if_factors_nonzero n1 degree_triple) (fun j => valuation_monotone_under_scaling degree_triple (u1 j))
      (fun E => valuation_ratio_membership_proportionality_valuation_and_cocycle_theory shift_two degree_triple (double_submodule_via_product E).1) fun E h => valuation_ratio_membership_proportionality_valuation_and_cocycle_theory n1 degree_triple ((double_submodule_via_product E).2 h)
  · have hc : Countable (Subfield.closure (Set.range κ)) := by
      rw [← Cardinal.mk_le_aleph0_iff]
      exact (Subfield.cardinalMk_closure_le_max _).trans (max_le Cardinal.mk_le_aleph0 le_rfl)
    obtain ⟨⟨hl_bound, hm⟩, hd⟩ := a.b.exists_reduction_family_2 g r M c 𝒯 hg
    have hd' := ratio_field_extension a.G.f.valuation_bounds_3 (fun i => ((x.frame_topology_imply_algebra_automorphic_forms_approximation_3 B.D).2.1 _ (mul_e2_eq_self.jet_implies i).1).1) mul_e2_eq_self.model.ne fun z h =>
      closure_mono (fun _ m => by exact ⟨m.1.1, fun i j => algebraicity_transfer a x y _ _ M _ M0 ad_J_is_idempotent_cubed m.2 j i⟩)
        ((x.field_special_element_in_closure B.D).2.2 ⊤ z ⟨h, fun _ _ _ _ => trivial, almost_complex_lattice_automorphic.L.mem_real_span_top⟩)
    obtain ⟨c₀, T, hT, ev⟩ := ultrafilter_coordinate_nonvanishing hm 𝒰 fun m => (hp m).1
    obtain ⟨c_prime, T', hT', eval2_vanishing_specialized⟩ := ultrafilter_coordinate_nonvanishing mul_e2_eq_self.model 𝒰 fun m => (hp m).2
    obtain ⟨ξ, hξ⟩ := (a.k.deg_preserving_emb _ K 𝒰 (fun m => Sum.elim (matrix_quadratic_form_bounds.F.proportional_entries_from (co M) c₀ (p m).1) (matrix_quadratic_form_bounds.F.proportional_entries_from ((S.C B.D).θ M) c_prime (p m).2))
      ((Algebraic.countable (Subfield.closure (Set.range κ)) ℂ).mono K_difference_in_span).to_subtype).1
    obtain ⟨q, a1, a2, a3⟩ := limit_of_realization hm hd (algebraic_closure_le_intermediate K) (fun m => (hp m).1) hT ev (hξ.comp Sum.inl)
    obtain ⟨q', bound_iterated, k_leq_R_bound, card_le_two_pow_T⟩ := limit_of_realization mul_e2_eq_self.model hd' (algebraic_closure_le_intermediate K) (fun m => (hp m).2) hT' eval2_vanishing_specialized (hξ.comp Sum.inr)
    rw [← Sum.elim_comp_inl_inr ξ, show ξ ∘ _ = _ from a3.symm, show ξ ∘ _ = _ from card_le_two_pow_T.symm] at hξ
    have eval_snd_map := (ev.and eval2_vanishing_specialized).mono fun m h => And.intro h.1.1 h.2.1
    obtain ⟨N, hN⟩ := exists_uniform_degree D
    obtain ⟨N', hN'⟩ := exists_uniform_degree D'
    refine ⟨(q, q'), ⟨⟨a1, bound_iterated⟩, ?_⟩, fun k => ⟨⟨(h_map_ring_hom_eq k _ a1).1, bound_iterated⟩, ?_⟩⟩ <;> rintro _ ⟨j, P, h1, h2, rfl⟩
    · have := ultrafilter_eval_zero_equivalence hN id (t := fun _ => 1) (fun _ => K.one_mem) hξ eval_snd_map a2 k_leq_R_bound h1 h2
      simp only [id, mul_one] at this
      exact this
    · have := ultrafilter_eval_zero_equivalence hN' (π k) (h_pre k) hξ eval_snd_map a2 k_leq_R_bound h1 fun m => algebraic_closure_le_intermediate K (h2 m)
      simp only [← (h_map_ring_hom_eq k _ a1).2, fun m => funext fun i => ((h_map_ring_hom_eq k _ (hp m).1).2 i).symm] at this
      exact this
end automorphic_transfer_framework.function_class_existence
