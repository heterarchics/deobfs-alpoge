import Proofs.cartan_subalgebra_variety
import Proofs.degree_height_lower_bound
import Proofs.ackermann_growth_bounds_3
import Proofs.group_action_lie_algebra

set_option autoImplicit false
noncomputable section
namespace theta_series_lie_algebra.lie_ideal_dimension_bounds
open matrix_quadratic_form_bounds MvPolynomial Finset good_triples_height approximation_growth_bounds approximation_growth_bounds.U.iterate_covering_property

theorem combine_tori {A κ : Type} {θ : A → κ → ℂ} {w ω : ℕ} {W : Set A} (h : integral_power_series_subring θ w ω W) : parametric_algebraic_dependence θ w ω W := fun c =>
  let ⟨_, P, p1, p2, ⟨⟨k, matrix_right_inverse, matrix_left_inverse⟩, two_pow_le_ack_three⟩, pow_four_le_two_pow⟩ := h c; ⟨P, p2, ⟨⟨k, matrix_right_inverse.trans (Nat.cast_le.1 p1), matrix_left_inverse⟩, two_pow_le_ack_three⟩, pow_four_le_two_pow⟩

theorem top (l1 : inverse_sq_list) (choice_q_H_pi_bound : symplectic_action_axiom) (l : symplectic_orbit_axioms_bundle) (g r M : ℕ) (lm : lifting_condition_integrality_embedding_bounded g M) : vector_weight_support M (extended_siegel_domain g r) := by
  obtain ⟨τ, hτ⟩ := (l1 g).2.2.2
  obtain ⟨𝔭, -, h⟩ := (l.orbit_stabilizer_axioms_2 g r).2.1
  obtain ⟨a, b, -⟩ := h _ ((l.orbit_decomposition_axioms_2 g r).2.1 τ hτ 0 0 Matrix.isSymm_zero).1
  have s := (lm.main_existence_with_rank r 𝔭 _ a).1
  rw [b] at s
  obtain ⟨T, -, e⟩ := s.1
  exact (Set.Subset.antisymm (fun _ m => (e.le m).1) fun p m => ⟨1, one_mem _, p, m, (group_action_lie_algebra.group_action_identity_group_action_lie_algebra_3 choice_q_H_pi_bound p).symm⟩ :
    jet_universe_contains_special_set (star_preserves_lie_bracket g r M) (extended_siegel_domain g r) = extended_siegel_domain g r) ▸ s

theorem main_convergence_proved (fx : symplectic_structure) (l1 : inverse_sq_list) (l : symplectic_orbit_axioms_bundle) (product_height : theta_series_lie_algebra.m_property) : iterate_covering_property := by
  rintro g r M b f lv hb hn hd f1 f_i_nonzero conditional_select δ V ⟨𝒢, g1, hV⟩
  obtain ⟨⟨𝒯, hM⟩, -⟩ := product_height g r M _ _ lv.good
  have hE := A.linear_relation_at_power_level fx hM (top l1 fx.gram_det_bounds l g r M lv) (Nat.add_le_add_right hn 2) (A.parametric_algebraic_dependence.mono hd (Nat.le_add_right b 2))
  have bound_iterated : (b + 2) ^ A.ceil_t_pow (Fintype.card (coefficient_sum_type g r M)) + 1 ≤ E 1 b := le_one_of_le_enum hb (Le.add (Le.pow (Le.add (.le_of_le_R le_rfl) .rational_num_bound)
    (Le.mul (Le.pow .rational_num_bound (Le.mul (Le.add (.le_of_le_R hn) .rational_num_bound) (Le.add (.le_of_le_R hn) .rational_num_bound))) (Le.pow (Le.add (.le_of_le_R hn) .rational_num_bound) .rational_num_bound))) .rational_num_bound)
  generalize (b + 2) ^ A.ceil_t_pow (Fintype.card (coefficient_sum_type g r M)) = b₀ at hE bound_iterated
  have e := Fintype.equivFin (coefficient_sum_type g r M)
  generalize Fintype.card (coefficient_sum_type g r M) = n at e hn
  have q_factor : Monotone fun e => f (E 1 e) := fun _ _ h => f1 (E_monotone 1 h)
  have f2 : ∀ x, x ≤ f (E 1 x) := fun x => (E_geq_R_monotone_lower_bound 1 x).trans (f_i_nonzero _)
  have k_leq_R_bound := E_geq_R_monotone_lower_bound 1 b
  have u := rational_num_bound hb hn q_factor f2 (k_leq_R_bound.trans (Nat.le_add_left _ δ))
  have index_three : 65536 ≤ b := hb
  have sY : ∀ W, good_pair_relation M V W → W ⊆ extended_siegel_domain g r := fun W h τ t => (hV.le (h.2.1 t)).1
  choose! q q_bracket_bound pm_identity ev_negation_identity using fun W (h : good_pair_relation M V W) => span_membership_set fx hM e h.1
  have one : ∀ {d p} G, G ∉ p → G.totalDegree ≤ f (E 1 d) → 1 ≤ d → (∀ W, good_pair_relation M V W → p < q W → G ∈ q W) →
      ∃ Fs : Finset (MvPolynomial (Fin n) ℂ), Fs.card ≤ f (E 1 d) ∧ (∀ F ∈ Fs, transcendence_approximation_main.is_pull_family ((⊤ : IntermediateField ℚ ℂ) : Set ℂ) (f (E 1 d))
        Finset.univ F ∧ F ∉ p) ∧ ∀ r ∈ q '' {W | good_pair_relation M V W}, p < r → ∃ F ∈ Fs, F ∈ r := fun {d p} G a1 a2 a3 a_le_t_minus_invR_times_J_with_Q =>
    ⟨{G}, (card_singleton G).trans_le (a3.trans (f2 d)), fun F hF => by
      rw [mem_singleton.1 hF]
      exact ⟨⟨fun h => a1 (h ▸ p.zero_mem), a2, subset_univ _, fun _ => IntermediateField.mem_top⟩, a1⟩,
      Set.forall_mem_image.2 fun W h l => ⟨G, mem_singleton_self G, a_le_t_minus_invR_times_J_with_Q W h l⟩⟩
  obtain ⟨t1, t2, sum_bounded_by_next_growth⟩ := transcendence_approximation_main.ideal_decomposition_implies_prime_chain_bound (transcendence_approximation_main.implication_chain transcendence_approximation_main.approximate_derivation_structure transcendence_approximation_main.comm_square_over_spec) n (δ + E 1 b) ⊤ (fun e => f (E 1 e))
    (q '' {W | good_pair_relation M V W}) (by omega) (by omega) q_factor f2 (Set.forall_mem_image.2 q_bracket_bound) fun d p hd hp hR => by
      by_cases ex : ∃ W, good_pair_relation M V W ∧ p < q W
      swap
      · exact ⟨∅, Nat.zero_le _, fun _ h => absurd h (notMem_empty _),
          Set.forall_mem_image.2 fun W h l => absurd ⟨W, h, l⟩ ex⟩
      obtain ⟨W₀, w_of_EE_identity, w_of_WEx_identity⟩ := ex
      obtain ⟨τ, hτ⟩ := w_of_EE_identity.1.2.1
      obtain ⟨G, a1, a2, a3⟩ | ⟨V', v1, v2, v3⟩ := negated_fin_embedding fx hM hE (bound_iterated.trans ((Nat.le_add_left _ _).trans hd)) e hp hR hτ (sY _ w_of_EE_identity hτ) w_of_WEx_identity.le
        (ev_negation_identity _ w_of_EE_identity)
      · exact one G a1 (a2.trans (f2 d)) (by omega) fun W h l => a3 _ W (sY W h) (pm_identity W h) (ev_negation_identity W h) l.le
      by_cases c : ∀ P ∈ 𝒢, rename e P ∈ p
      · obtain ⟨Θ, ⟨⟨k, matrix_right_inverse, matrix_left_inverse⟩, -⟩, ⟨σ, s1, s2⟩, cancellation_mod_three⟩ := conditional_select _ V' v1 (A.parametric_algebraic_dependence.mono (combine_tori v3) (E_geq_R_monotone_lower_bound 1 d))
        refine one (rename e Θ) (fun h => s2 ((v2 Θ k matrix_left_inverse).1 h σ s1)) ((totalDegree_rename_le _ _).trans
          (matrix_left_inverse.totalDegree_le.trans matrix_right_inverse)) (by omega) fun W h l => (ev_negation_identity W h Θ k matrix_left_inverse).2 ?_
        have c1 : W ⊆ V' := vanishing_transfer_implies_subset v1.1 h.1.1 fun Q k a b => (ev_negation_identity W h Q k a).1 (l.le ((v2 Q k a).2 b))
        refine cancellation_mod_three W h.1 c1 (h.2.2 V' v1 (c1.ssubset_of_ne fun z => l.not_ge (integral_lub_minimal (pm_identity W h) (ev_negation_identity W h) (z ▸ v2)))
          fun σ s => hV.ge ⟨by obtain ⟨T, -, rfl⟩ := v1.1; exact s.1, fun P a => ?_⟩)
        obtain ⟨⟨k, -, matrix_left_inverse⟩, -⟩ := g1 P a
        exact (v2 P k matrix_left_inverse).1 (c P a) σ s
      · obtain ⟨P, c⟩ := not_forall.1 c
        obtain ⟨a, c⟩ := Classical.not_imp.1 c
        obtain ⟨⟨k, matrix_right_inverse, matrix_left_inverse⟩, -⟩ := g1 P a
        exact one _ c ((totalDegree_rename_le _ _).trans (matrix_left_inverse.totalDegree_le.trans (le_trans (by omega) (f2 d))))
          (by omega) fun W h _ => (ev_negation_identity W h P k matrix_left_inverse).2 fun σ s => (hV.le (h.2.1 s)).2 P a
  have eq : ∀ {W W' r}, vector_weight_support M W → vector_weight_support M W' → compatibility_condition_extension_data_boundedness (co M) e r W → compatibility_condition_extension_data_boundedness (co M) e r W' → W = W' := fun a b c d =>
    (vanishing_transfer_implies_subset b.1 a.1 fun Q k h z => (c Q k h).1 ((d Q k h).2 z)).antisymm
      (vanishing_transfer_implies_subset a.1 b.1 fun Q k h z => (d Q k h).1 ((c Q k h).2 z))
  have inj : Set.InjOn q {W | good_pair_relation M V W} := fun W h W' h' z => eq h.1 h'.1 (ev_negation_identity W h) (z ▸ ev_negation_identity W' h')
  have double_submodule_via_product : δ + E 1 b ≤ (fun e => E 1 (f (E 1 e)))^[b + 2] (δ + E 1 b) :=
    Function.monotone_iterate_of_id_le (f := fun e => E 1 (f (E 1 e)))
    (fun e => (f2 e).trans (E_geq_R_monotone_lower_bound 1 _)) (Nat.zero_le (b + 2)) (δ + E 1 b)
  generalize (fun e => E 1 (f (E 1 e)))^[b + 2] (δ + E 1 b) = ω at u double_submodule_via_product ⊢
  refine ⟨t1.of_finite_image inj, (inj.ncard_image.ge.trans t2).trans u, fun W h => ?_⟩
  obtain ⟨τ, hτ⟩ := h.1.2.1
  obtain ⟨G, a1, -, a3⟩ | ⟨V', v1, v2, v3⟩ := negated_fin_embedding fx hM hE (bound_iterated.trans ((Nat.le_add_left _ _).trans double_submodule_via_product)) e (q_bracket_bound W h) (transcendence_approximation_main.R.monotone_property_in_exponent
    ((Nat.le_self_pow (by positivity) _).trans u) (sum_bounded_by_next_growth _ ⟨W, h, rfl⟩)) hτ (sY W h hτ) le_rfl (ev_negation_identity W h)
  · exact absurd (a3 _ W (sY W h) (pm_identity W h) (ev_negation_identity W h) le_rfl) a1
  · obtain rfl := eq h.1 v1 (ev_negation_identity W h) v2
    exact combine_tori v3

theorem invariant_under_reindexing_lie_ideal_dimension_bounds {A κ κ' : Type} {θ : A → κ → ℂ} {θ' : A → κ' → ℂ} (e : κ' ≃ κ) (h : ∀ p i, θ' p i = θ p (e i)) (K : Set ℂ) :
    F.homogeneous_poly_eval_set_irreducible_component_dimension_3 θ' K = F.homogeneous_poly_eval_set_irreducible_component_dimension_3 θ K := by
  have k : ∀ {κ κ' : Type} {θ : A → κ → ℂ} {θ' : A → κ' → ℂ} (e : κ' ≃ κ), (∀ p i, θ' p i = θ p (e i)) →
      F.homogeneous_poly_eval_set_irreducible_component_dimension_3 θ' K ⊆ F.homogeneous_poly_eval_set_irreducible_component_dimension_3 θ K := by
    rintro κ κ' θ θ' e h _ ⟨k, P, a, b, rfl⟩
    refine ⟨k, rename e P, a.rename_isHomogeneous, fun m => ?_, _root_.funext fun p => by
      rw [eval_rename]; exact congrArg (eval · P) (_root_.funext (h p))⟩
    obtain ⟨m, rfl⟩ := Finsupp.mapDomain_surjective e.surjective m
    rw [coeff_rename_mapDomain _ e.injective]; exact b m
  exact (k e h).antisymm (k e.symm fun p i => by rw [h, e.apply_symm_apply])
theorem condition_transfer_under_equiv {A κ κ' : Type} {θ : A → κ → ℂ} {θ' : A → κ' → ℂ} (e : κ' ≃ κ) (h : ∀ p i, θ' p i = θ p (e i)) {w ω : ℕ}
    {W : Set A} (d : parametric_algebraic_dependence θ' w ω W) : parametric_algebraic_dependence θ w ω W := fun c =>
  let ⟨P, a, b, z⟩ := d (e.symm ∘ c)
  ⟨P, a, b, fun p m => (congrArg (eval · P) (_root_.funext fun i => by simp [h])).trans (z p m)⟩
theorem diagonalization_existence (l : symplectic_orbit_axioms_bundle) (b : frobenius_lift_theta_axioms_bundle) {g r M R : ℕ} (lm : lifting_condition_integrality_embedding_bounded g M) (h_block_diag_support : growth_param_conditions R) (amf_construction : size_bound_condition_good_triples_height g r M R) :
    ∃ (D : cell_lifting_data g r M ⊥) (e : Fin D.n ≃ coefficient_sum_type g r M), parameter_size_constraints_complexity_degree_bounds D (E 1 R) ∧ ∀ T i, D.θ T i = co M T (e i) := by
  obtain ⟨⟨𝒯, hM⟩, -⟩ := b.exists_reduction_family_2 g r M _ _ lm.good
  obtain ⟨D, e, d1, d2⟩ := good_triples_height.siegel_parabolic_covering.diagonalization_with_degree_one l.orbit_stabilizer_axioms_2 (b.ps_val_galois g r M _ _ lm.good) hM
  refine ⟨D, e, ⟨⟨amf_construction.1.trans (E_geq_R_monotone_lower_bound 1 R), amf_construction.2.trans (E_geq_R_monotone_lower_bound 1 R)⟩, (good_triples_height.siegel_parabolic_covering.n_and_delta_power_bounded_by_E (δ := 0) h_block_diag_support (Nat.le_of_add_right_le amf_construction.2)
    (Nat.le_of_add_left_le amf_construction.2) ((E_geq_R_monotone_lower_bound 95 M).trans amf_construction.1) (Nat.zero_le _) ?_).1,
    fun i => (d1 i).trans_le (le_trans (by norm_num) (h_block_diag_support.E 1)), bot_le⟩, d2⟩
  exact ((Fintype.card_fin _).symm.trans (Fintype.card_congr e)).trans_le (good_triples_height.siegel_parabolic_covering.card_bound_finite_set g r M)

theorem box (σ : Type) [Fintype σ] (Z : ℕ) : ∃ s : Finset (MvPolynomial σ ℤ),
    s.card ≤ (2 ^ Z + 1 + 2 ^ Z) ^ (Z + 1) ^ Fintype.card σ ∧ ∀ f, bounded_strip_region Z f → f ∈ s := by
  classical
  let φ : MvPolynomial σ ℤ → (σ → Fin (Z + 1)) → ℤ := fun f m => f.coeff (Finsupp.equivFunOnFinite.symm fun i => (m i : ℕ))
  have inj : Set.InjOn φ {f | bounded_strip_region Z f} := fun f hf f' hf' h => MvPolynomial.ext _ _ fun m => by
    by_cases z : ∀ i, m i < Z + 1
    · simpa [φ] using congrFun h fun i => ⟨m i, z i⟩
    · obtain ⟨i, hi⟩ := not_forall.1 z
      have : ∀ f : MvPolynomial σ ℤ, bounded_strip_region Z f → f.coeff m = 0 := fun f h => by_contra fun n => hi (Nat.lt_succ_of_le
        ((monomial_le_degreeOf i (mem_support_iff.2 n)).trans ((degreeOf_le_totalDegree f i).trans h.1)))
      rw [this f hf, this f' hf']
  have mp : ∀ f ∈ {f | bounded_strip_region Z f}, φ f ∈ ((Fintype.piFinset fun _ => Icc (-2 ^ Z : ℤ) (2 ^ Z) :
      Finset ((σ → Fin (Z + 1)) → ℤ)) : Set ((σ → Fin (Z + 1)) → ℤ)) :=
    fun f h => mem_coe.2 <| Fintype.mem_piFinset.2 fun m => mem_Icc.2 (abs_le.1 (h.2 _))
  have fin := Set.Finite.of_injOn mp inj (finite_toSet _)
  refine ⟨fin.toFinset, ?_, fun f h => fin.mem_toFinset.2 h⟩
  rw [← Set.ncard_eq_toFinset_card _ fin]
  refine (Set.ncard_le_ncard_of_injOn φ mp inj (finite_toSet _)).trans ?_
  rw [Set.ncard_coe_finset, Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fun, Fintype.card_fin, Int.card_Icc]
  exact Nat.pow_le_pow_left (Int.toNat_le.2 (by push_cast; omega)) _

theorem exponential_bound_le_E {R w : ℕ} (h_block_diag_support : growth_param_conditions R) (hw : w ≤ R) :
    (R + R * (w + 2)) * (2 ^ R + 1 + 2 ^ R) ^ (R + 1) ^ (w + 2) ≤ E 1 R := by
  have a : ∀ i, Le i R R := fun _ => Le.le_of_le_R le_rfl
  have c : ∀ i, Le (i + 1) R (w + 2) := fun _ => Le.add (.le_of_le_R hw) .rational_num_bound
  have d : ∀ i, Le (i + 2) R (2 ^ R) := fun i => Le.pow .rational_num_bound (a i)
  have h : Le 7 R _ := ((a 5).add ((a 4).mul (c 3))).mul
    ((((d 0).add (Le.rational_num_bound (a := 1))).add (d 1)).pow (((a 1).add (Le.rational_num_bound (a := 1))).pow (c 1)))
  exact le_one_of_le_enum h_block_diag_support h.mono

theorem frobenius_lift_degree_bound_result (l : symplectic_orbit_axioms_bundle) (b : frobenius_lift_theta_axioms_bundle) (p2 : linear_recurrence_and_polynomial_bounds.lie_adjoint_and_bilinear_forms) : gamma_condition := by
  intro z g M lv lm r w R amf_construction hw
  classical
  have h_block_diag_support : growth_param_conditions R := (lv.product_with_multiplier.E 95).mono amf_construction.1
  obtain ⟨D, e, nilpotent_vector_in_span, d2⟩ := diagonalization_existence l b lm h_block_diag_support amf_construction
  obtain ⟨s₀, s1, s2⟩ := box (Fin (w + 2)) R
  obtain ⟨s, cancellation_mod_three, existence_bound_nat_param⟩ : ∃ s : Finset (MvPolynomial (Fin (w + 2)) ℤ), s.card ≤ s₀.card ∧
      ∀ f, f ∈ s ↔ f ≠ 0 ∧ bounded_strip_region R f ∧ ∃ k, f.IsHomogeneous k :=
    ⟨s₀.filter _, card_filter_le _ _, fun f => mem_filter.trans (and_iff_right_of_imp fun h => s2 f h.2.1)⟩
  choose! k hk using fun f (h : f ∈ s) => ((existence_bound_nat_param f).1 h).2.2
  let 𝒢 := Set.range fun c : Fin (w + 2) → coefficient_sum_type g r M =>
    (rename (Sum.inr ∘ e.symm ∘ c) (∏ f ∈ s, f) : MvPolynomial (Fin 0 ⊕ Fin D.n) ℤ)
  have pr : valuation_matrix_data (E 1 R) 𝒢 := by
    rintro _ ⟨c, rfl⟩
    refine ⟨mv_poly_height_bound_mono (b := (R + R * (w + 2)) * s.card) (fun t ρ r1 r2 => ?_) ((Nat.mul_le_mul_left _ (cancellation_mod_three.trans s1)).trans ?_),
      ∑ f ∈ s, k f, fun m' hm => ?_⟩
    · rw [aeval_rename, map_prod, norm_prod, pow_mul, pow_mul, ← mul_pow, ← prod_const]
      refine prod_le_prod₀ (fun _ _ => norm_nonneg _) fun f hf => (p2 _ f R (2 ^ R) ((existence_bound_nat_param f).1 hf).2.1.1
        (fun m => by exact_mod_cast ((existence_bound_nat_param f).1 hf).2.1.2 m) _ ρ r1 fun i => r2 _).trans ?_
      have : (R : ℝ) + 1 ≤ 2 ^ R := by exact_mod_cast Nat.lt_two_pow_self
      rw [Fintype.card_fin, pow_add (2 : ℝ), pow_mul, mul_comm ((2 : ℝ) ^ R)]
      have p : (0 : ℝ) ≤ 2 ^ R := pow_nonneg zero_le_two R
      exact mul_le_mul (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (add_nonneg (Nat.cast_nonneg R) zero_le_one) this _) p)
        (pow_le_pow_right₀ r1 (Nat.le_add_right _ _)) (pow_nonneg (zero_le_one.trans r1) R) (mul_nonneg (pow_nonneg p _) p)
    · rw [Fintype.card_fin]
      exact exponential_bound_le_E h_block_diag_support hw
    · obtain ⟨m₀, rfl, h₀⟩ := coeff_rename_ne_zero _ _ _ hm
      rw [← IsHomogeneous.prod s (fun f => f) k hk h₀, Finsupp.weight_apply, Finsupp.weight_apply,
        Finsupp.sum_mapDomain_index (by simp) fun _ _ _ => add_smul _ _ _]
      rfl
  have eZ : ∀ a, approximation_structure_probabilistic_independence_bounds (extended_siegel_domain g r) D.θ 𝒢 a = construct_step_element g r M w R := fun a => Set.ext fun T => and_congr_right fun _ => by
    refine Set.forall_mem_range.trans (forall_congr' fun c => ?_)
    rw [aeval_rename, map_prod, prod_eq_zero_iff, show Sum.elim a (D.θ T) ∘ Sum.inr ∘ e.symm ∘ c = co M T ∘ c from
      _root_.funext fun i => by simp [d2]]
    simp only [existence_bound_nat_param, and_assoc]
  refine ⟨invariant_under_reindexing_lie_ideal_dimension_bounds e d2 _ ▸ eZ _ ▸ (A.good_set_preservation pr F.algebraic_closure_Q_in_C Fin.elim0).root_map_closed_map subset_rfl, ?_⟩
  obtain ⟨ω, a1, a2, a3, a_le_t_minus_invR_times_J_with_Q⟩ := z g M lv r ⊥ D _ nilpotent_vector_in_span 0 (Nat.zero_le _) 𝒢 pr Fin.elim0 1 0
    ⟨⊥, {}, Fin.elim0, IntermediateField.finrank_bot.le, fun i => i.elim0, by simp [height_bounds_and_theta_series_approximation.ht]⟩
  rw [eZ, show F.theta_specialization D.θ = F.theta_specialization (co M) from invariant_under_reindexing_lie_ideal_dimension_bounds e d2 _] at a2 a3 a_le_t_minus_invR_times_J_with_Q
  rw [E_add_cancel] at a1
  have h : ω ≤ E (700 * ((g + r) ^ 2 + 3)) R := by
    refine le_trans ?_ ((approximate_function h_block_diag_support (Le.pow (Le.rational_num_bound (a := 3)) (Le.le_of_le_R (le_refl (E (600 * ((g + r) ^ 2 + 3) + 1) R))))).trans
      (E_mono_left (by omega) R))
    generalize E (600 * ((g + r) ^ 2 + 3) + 1) R = c at a1
    norm_num at a1
    exact_mod_cast a1
  exact ⟨a2, a3.trans h, fun W m => A.parametric_algebraic_dependence.mono (condition_transfer_under_equiv e d2 (a_le_t_minus_invR_times_J_with_Q W m).1) h⟩

end theta_series_lie_algebra.lie_ideal_dimension_bounds
