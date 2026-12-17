import Proofs.graded_module_annihilation
import Proofs.transcendence_basis_transfer_2
import Proofs.valuation_inequality_char_zero

set_option autoImplicit false
noncomputable section
namespace derivation_approximation_framework
open IntermediateField GT reduction_valuation_roth Submodule Set Filter
open transcendence_bounded_freeness.dual_pair_separation (dual_pair_separation p_basis_structure approximation_transfer_3 residue_field_of_W reduction_mod_W CompatibleResidueMapClass map_stab)
open transcendence_bounded_freeness.char_zero_reduction_valuation (good_ring def_bounded_approximation_arrays_2 GoodValuationFamily)
open special_subvariety_dynamical_conjectures (dual_algebraic_closure_Q)
theorem field_extension_finitely_generated.m_theorem {K : Type} [Field K] [Algebra dual_algebraic_closure_Q K] (h : field_extension_finitely_generated dual_algebraic_closure_Q K) : good_ring dual_algebraic_closure_Q K :=
  { char_zero_extension dual_algebraic_closure_Q K with
    fg := h
    reg := fun a p => mem_bot.2 (minpoly.degree_eq_one_iff.1 (IsAlgClosed.degree_eq_one_of_irreducible _ (minpoly.irreducible p.isIntegral))) }
theorem tangent_space_structure.derivation_wronskian_property_transfer {k K σ : Type} [Field k] [CharZero k] [Field K] [Algebra k K] [Fintype σ] [DecidableEq σ] {z : σ → K} {D : σ → Derivation k K K} (h : tangent_space_structure z D) : dual_pair_separation z D :=
  ⟨h.dual, h.tb.1, h.fin, h.adjoin_separable⟩
theorem derivation_wronskian_normalization {Ω R κ : Type} [Field Ω] [Field R] [Algebra Ω R] [Fintype κ] [DecidableEq κ] {y : κ → R} {D : κ → Derivation Ω R R} (h : tangent_space_structure y D) :
    derivative_matrix_determinant (D ·) (Option.elim · 1 y) = 1 := by
  rw [derivative_matrix_determinant, ← Matrix.det_submatrix_equiv_self (Equiv.optionEquivSumPUnit.{0} κ).symm]
  refine Eq.trans (congrArg Matrix.det (show _ = Matrix.fromBlocks 1 0 (.of fun _ => y) 1 from ?_)) (by rw [Matrix.det_fromBlocks_zero₁₂]; simp)
  ext (a | a) (b | b) <;> simp [h.dual, Matrix.one_apply]
theorem span_product_of_algebra_maps {Ω R L I : Type} [Field Ω] [Field R] [Field L] [Algebra Ω R] [Algebra Ω L] [Fintype I] [DecidableEq I] (ι : I → R →ₐ[Ω] L) {n : ℕ} (g : Fin n → R) :
    span Ω (range fun J : I → Fin n => ∏ i, ι i (g (J i))) = ∏ i, (span_of_images Ω g).map (ι i).toLinearMap := by
  simp only [span_of_images, Submodule.map_span]
  rw [Submodule.prod_span]
  congr 1
  ext a
  rw [Set.mem_fintype_prod]
  refine ⟨fun ⟨J, e⟩ => ⟨_, fun i => ⟨_, ⟨J i, rfl⟩, rfl⟩, e⟩, fun ⟨f, p, e⟩ => ?_⟩
  choose c q r using p
  choose J s using q
  exact ⟨J, (Finset.prod_congr rfl fun i _ => (congrArg (ι i) (s i)).trans (r i)).trans e⟩

section
variable {Ω R τ κ : Type} [Field Ω] [Field R] [Algebra dual_algebraic_closure_Q Ω] [Algebra Ω R] [Algebra dual_algebraic_closure_Q R] [Fintype τ] [Fintype κ] [DecidableEq τ] [DecidableEq κ]
  (W : def_bounded_approximation_arrays_2 dual_algebraic_closure_Q) (t : τ → Ω) (y : κ → R) (m N ρ : ℕ) (E V : Submodule Ω R) (K : ℕ → Submodule Ω R) (p : ℕ)
def degree_bound_structure [CompatibleResidueMapClass (W Ω p) (W R p)] (C : residue_field_of_W (W R p) →+ residue_field_of_W (W R p)) (J : ℕ) (F : ℕ → Submodule (residue_field_of_W (W Ω p)) (residue_field_of_W (W R p))) (n : ℕ → ℕ) : Prop :=
  F 0 = map_stab _ _ E ∧ ∀ a, n a ≤ ρ ∧ map_stab _ _ E ≤ F a ∧ F a ≤ map_stab _ _ V ∧ surjective_pair_condition p (reduction_mod_W _ ∘ y) C (F a ^ (J - n a) * map_stab _ _ (K (n a))) (F (a + 1)) ∧ (ρ ≤ a → F a = F ρ)
def diagram_energy_bounds (G : Set R) : Prop := ∃ (_ : CompatibleResidueMapClass (W Ω p) (W R p)) (C : _) (j J : ℕ) (F : _) (n : _), p_basis_structure p (reduction_mod_W (W R p) ∘ Sum.elim (algebraMap Ω R ∘ t) y) C ∧ p = m * j + 1 ∧
  J + N = (m - 1) * j + 1 ∧ degree_bound_structure W y ρ E V K p C J F n ∧ G = submodule_filter_set W V p (F ρ)
end
theorem main_normal_subgroup_representation_result : main_theorem_statement_derivation_approximation_framework := by
  intro lifted_char_poly_eval _ pow model cert init fin existence_filtered_submodule_chain main_result_assembly_reduction_mod_ideal_transfer limit_result_composition_covering_transfer_prime_ideals fixed_point_consequence main_theorem Ω R τ κ _ _ _ _ _ _ _ _ _ _ t y D tangent_struct tb successor_x property_transfer_to_module gt W hW
  have := char_zero_extension dual_algebraic_closure_Q Ω
  obtain ⟨M, x, θ, e, N, half_dim_intersection⟩ := model Ω R successor_x.fg κ y D successor_x gt
  obtain ⟨m, hm⟩ : ∃ m, m = e * (Fintype.card κ + 2) + 1 := ⟨_, rfl⟩
  have m1 : 1 < m := hm ▸ Nat.succ_lt_succ (Nat.mul_pos half_dim_intersection.pos (Nat.succ_pos _))
  have norm_ratio_bound_special := (cert Ω R successor_x.fg κ y D successor_x M x θ e N half_dim_intersection).2
  obtain ⟨V, hV⟩ : ∃ V : Submodule Ω R, ∀ g, g ∈ V ↔ full_diophantine_data D m (fun _ => 1) g := ⟨_, fun _ => pred_intersection_iff⟩
  have perm_invariant_family_pointwise : V.FG := by
    obtain ⟨δ, d0, c, n, μ, h⟩ := fin Ω R successor_x.fg κ y D successor_x Empty Empty.elim
    refine ((((fg_span ((finite_range y).insert 1)).pow (c * (m + 0 + 1))).mul (finite_index_family_fg μ)).map (LinearMap.mulLeft Ω (δ ^ (m + 0 + 1))⁻¹)).of_le fun g p =>
      ⟨_, h m 0 g (by simpa only [pow_zero] using (hV g).1 p), inv_mul_cancel_left₀ (pow_ne_zero _ d0) g⟩
  have cubic_polynomial_derivation_existence_localization := tangent_struct.trans successor_x.fg
  obtain ⟨D₀, f₀, -⟩ := (lifted_char_poly_eval dual_algebraic_closure_Q Ω tangent_struct τ t tb).1
  obtain ⟨D', f', -⟩ := (lifted_char_poly_eval dual_algebraic_closure_Q R cubic_polynomial_derivation_existence_localization _ _ (transcendence_basis_glue tb successor_x.tb)).1
  obtain ⟨l, K, hl, ch, hK, d, quotient_finite_rank, d0, kaehler_d⟩ := existence_filtered_submodule_chain Ω R successor_x.fg κ y D successor_x M x θ e N half_dim_intersection τ (fun a => (D' (.inl a)).restrictScalars ℤ) V m (Module.finrank Ω V + 1)
    (fun a c => ⟨_, ((f₀.pair_def f' c).1 a).symm⟩) perm_invariant_family_pointwise (zero_lt_one.trans m1)
  have ρV := Nat.lt_add_one (Module.finrank Ω V)
  generalize Module.finrank Ω V + 1 = ρ at hl ch hK ρV
  have wt : ∀ i, e * (m * l) + i * m = m * (e * l + i) := fun i => by ring
  have sd : ∀ i ≤ ρ, i * m * (Fintype.card κ + 1) ≤ m * l := fun i h => by
    rw [mul_comm i, mul_assoc]
    exact Nat.mul_le_mul_left _ ((Nat.mul_le_mul_right _ h).trans hl)
  have exponential_growth_bound_height_bound_thue_siegel : ∀ i ≤ ρ, (K i).FG := fun i h => (fg_of_derivation_expression _ x θ _ _).of_le (hK i h)
  have finite_vanishing_set_exists := limit_result_composition_covering_transfer_prime_ideals Ω R τ κ t y D tangent_struct tb successor_x property_transfer_to_module gt W hW m m1 (e * l) ρ V K perm_invariant_family_pointwise hV fun i h => ⟨exponential_growth_bound_height_bound_thue_siegel i h, fun g p => wt i ▸ norm_ratio_bound_special _ _ (sd i h) g (hK i h p)⟩
  have ld := main_result_assembly_reduction_mod_ideal_transfer Ω R τ κ t y D tangent_struct tb successor_x property_transfer_to_module gt W hW M x θ e N l (K 0) half_dim_intersection m hm d quotient_finite_rank d0 kaehler_d
  obtain ⟨l₀, b₀, n₀, g₀, s₀, t₀, h₀⟩ := init dual_algebraic_closure_Q Ω R τ κ t y D tangent_struct tb successor_x property_transfer_to_module gt M x θ e N half_dim_intersection (Fintype.card κ + 2) 1 (by omega) _ le_rfl
  choose def_index_map witt_frobenius_correction_poly abs_norm_prod_eq_one unit_inverse_in_group extend_scalars_submodule_theta_series_lie_algebra _ hK' using fun i : Fin (ρ + 1) =>
    init dual_algebraic_closure_Q Ω R τ κ t y D tangent_struct tb successor_x property_transfer_to_module gt M x θ e N half_dim_intersection _ _ (sd i i.is_le) _ (hK i i.is_le)
  have bounded_degree_exponent_type_polynomial_vanishing_cardinality_bo : multiplicative_submultiplicative Ω (D ·) x θ (Fintype.card κ + 2) 1 ≤ V := fun g p => (hV g).2 (hm ▸ norm_ratio_bound_special _ 1 (by omega) g p)
  have x_i_in_e : ∀ a ∈ range x, θ ^ (Fintype.card κ + 2) * a ∈ multiplicative_submultiplicative Ω (D ·) x θ (Fintype.card κ + 2) 1 := fun a h => by
    choose J left_kernel_of_one_minus_eps using fun o : Option κ => half_dim_intersection.mem (show o.elim 1 y ∈ insert 1 (range y) by
      cases o
      exacts [.inl rfl, .inr ⟨_, rfl⟩])
    rw [multiplicative_submultiplicative, show Fintype.card κ + 2 - 1 * (Fintype.card κ + 1) = 1 by omega, pow_one, pow_one]
    have w : (1 : R) ∈ bounded_growth_witness Ω (D ·) x := Submodule.subset_span ⟨J, (congrArg _ (funext left_kernel_of_one_minus_eps)).trans (derivation_wronskian_normalization successor_x)⟩
    simpa only [mul_one] using Submodule.mul_mem_mul (Submodule.mul_mem_mul (mem_span_singleton_self (θ ^ (Fintype.card κ + 2))) w) (show a ∈ span_of_images Ω x from Submodule.subset_span h)
  rw [← hm] at h₀
  generalize multiplicative_submultiplicative Ω (D ·) x θ (Fintype.card κ + 2) 1 = E at ld s₀ bounded_degree_exponent_type_polynomial_vanishing_cardinality_bo x_i_in_e
  have ev := fixed_point_consequence Ω R τ κ t y D tangent_struct tb successor_x property_transfer_to_module gt W hW m m1 (e * l) ρ E V K D' f' perm_invariant_family_pointwise ρV bounded_degree_exponent_type_polynomial_vanishing_cardinality_bo ch finite_vanishing_set_exists ld
  obtain ⟨lb, b, -, hb⟩ := ((finite_range b₀).union (finite_iUnion fun i => finite_range (witt_frobenius_correction_poly i))).fin_param
  have theta_nonvanishing_teichmuller_lift_congruence := pow_ne_zero (Fintype.card κ + 2) half_dim_intersection.ne
  have x1 := x_i_in_e 1 (half_dim_intersection.mem (.inl rfl))
  have := tangent_struct.m_theorem
  have := cubic_polynomial_derivation_existence_localization.m_theorem
  have key : ∀ p, ∃ G : Set R, (∀ g, (g ∈ E → g ∈ W R p → g ∈ G) ∧ (g ∈ G → g ∈ V ∧ g ∈ W R p)) ∧
      ((∃ G, diagram_energy_bounds W t y m (e * l) ρ E V K p G) → diagram_energy_bounds W t y m (e * l) ρ E V K p G) := fun p => by
    by_cases h : ∃ G, diagram_energy_bounds W t y m (e * l) ρ E V K p G
    · obtain ⟨G, h⟩ := h
      refine ⟨G, ?_, fun _ => h⟩
      obtain ⟨_, C, j, J, F, n, -, -, -, q, rfl⟩ := h
      exact fun g => ⟨fun a c => ⟨bounded_degree_exponent_type_polynomial_vanishing_cardinality_bo a, c, (q.2 ρ).2.1 (Submodule.subset_span ⟨g, a, rfl⟩)⟩, fun a => ⟨a.1, a.2.1⟩⟩
    · exact ⟨{g | g ∈ E ∧ g ∈ W R p}, fun g => ⟨And.intro, fun a => ⟨bounded_degree_exponent_type_polynomial_vanishing_cardinality_bo a.1, a.2⟩⟩, fun a => (h a).elim⟩
  choose G hG predicate_closed_under_iterate using key
  have ex : ∀ᶠ p in approximation_transfer_3, p % m = 1 → diagram_energy_bounds W t y m (e * l) ρ E V K p (G p) := by
    filter_upwards [ev, (transcendence_bounded_freeness.char_zero_reduction_valuation.full_closure_structure_instance W hW Ω R).1, (transcendence_bounded_freeness.char_zero_reduction_valuation.full_closure_structure_instance W hW dual_algebraic_closure_Q R).1, (transcendence_bounded_freeness.char_zero_reduction_valuation.reduction_preserves_trace_and_discriminant_foundations_2 W hW R R).2 _ _ D' f'.derivation_wronskian_property_transfer, transcendence_bounded_freeness.char_zero_reduction_valuation.valuation_bound_submodule.eventually_prime_reduction_valuation_finite_generation,
      (eventually_ge_atTop (m * (e * l) + 1)).filter_mono (inf_le_left : approximation_transfer_3 ≤ atTop)] with p a ⟨⟨_⟩, _⟩ ⟨⟨_⟩, _, _⟩ c pp log_cubed_bound h
    obtain ⟨D₁, fr, -⟩ := c
    obtain ⟨C, hC⟩ := transcendence_bounded_freeness.dual_pair_separation.existence_of_constant_main p (residue_field_of_W (W dual_algebraic_closure_Q p)) _ _ _ D₁ pp fr
    have e1 : p = m * (p / m) + 1 := h ▸ (Nat.div_add_mod p m).symm
    have e2 : e * l ≤ (m - 1) * (p / m) + 1 := ((Nat.le_of_mul_le_mul_left (Nat.le_of_add_le_add_right (log_cubed_bound.trans_eq e1)) (by omega)).trans
      (Nat.le_mul_of_pos_left _ (by omega))).trans (Nat.le_succ _)
    obtain ⟨F, n, q⟩ := a C _ _ hC e1 (Nat.sub_add_cancel e2)
    exact predicate_closed_under_iterate p ⟨_, _, C, _, _, F, n, hC, e1, Nat.sub_add_cancel e2, q, rfl⟩
  refine ⟨m, m1, (Fintype.card τ + 1) * m, lb, b, E, V, G, perm_invariant_family_pointwise, fun z => theta_nonvanishing_teichmuller_lift_congruence (by simpa [z] using x1), bounded_degree_exponent_type_polynomial_vanishing_cardinality_bo, top_unique (half_dim_intersection.top.ge.trans (IntermediateField.adjoin.mono _ _ _ fun a h =>
    ⟨_, x_i_in_e a h, _, x1, by rw [mul_one, mul_div_cancel_left₀ _ theta_nonvanishing_teichmuller_lift_congruence]⟩)), fun g => (hV g).1, hG, fun I _ _ L _ _ _ _ ι power_2 => ?_⟩
  have main_theorem_chain_3_main_implication_chains := main_theorem Ω R τ κ t y D tangent_struct tb successor_x property_transfer_to_module gt W hW I L ι power_2 V
  have gen : ∀ {n w c l' : ℕ} {b' : Fin l' → Ω} (g : Fin n → R), range b' ⊆ range b → (∀ J : I → Fin n, good_function_structure_probabilistic_independence_bounds dual_algebraic_closure_Q t y ι w c b' (∏ i, ι i (g (J i)))) →
      ∃ U : Submodule dual_algebraic_closure_Q L, U.FG ∧ span Ω U = ∏ i, (span_of_images Ω g).map (ι i).toLinearMap ∧ ∀ f ∈ U, good_function_structure_probabilistic_independence_bounds dual_algebraic_closure_Q t y ι w c b f := fun g r h =>
    ⟨_, fg_span (finite_range _), (span_span_of_tower _ _ _).trans (span_product_of_algebra_maps ι g), fun f q => pred_extension_iff.1
      (Submodule.span_le.2 (range_subset_iff.2 fun J => pred_extension_iff.2 ((h J).mono le_rfl r)) q)⟩
  obtain ⟨c₀, h₀⟩ := h₀ I
  obtain ⟨M₀, a1, a2, a3⟩ := gen g₀ (hb ▸ subset_union_left) (h₀ L ι power_2)
  rw [s₀] at a2
  have : ∀ i, ∃ U : Submodule dual_algebraic_closure_Q L, i ≤ ρ → (K i).FG ∧ U.FG ∧ span Ω U = ∏ j, (K i).map (ι j).toLinearMap ∧ ∃ c', ∀ g ∈ U, good_function_structure_probabilistic_independence_bounds dual_algebraic_closure_Q t y ι (m * (e * l + i)) c' b g := fun i => by
    by_cases h : i ≤ ρ
    · obtain ⟨c, q⟩ := hK' ⟨i, Nat.lt_succ_of_le h⟩ I
      obtain ⟨U, u1, primrec_snd_unpair, witt_vector_generator_root_height_bounds_3_2⟩ := gen _ (hb ▸ (subset_iUnion (fun i => range (witt_frobenius_correction_poly i)) _).trans subset_union_right) (q L ι power_2)
      exact ⟨U, fun _ => ⟨exponential_growth_bound_height_bound_thue_siegel i h, u1, by rw [primrec_snd_unpair, extend_scalars_submodule_theta_series_lie_algebra], c, wt i ▸ witt_vector_generator_root_height_bounds_3_2⟩⟩
    · exact ⟨⊥, fun a => (h a).elim⟩
  choose 𝒦 cone_indep_bounds using this
  have it : ∀ a, ∃ M : Submodule dual_algebraic_closure_Q L, M.FG ∧ (∀ g ∈ M, good_function_structure_probabilistic_independence_bounds dual_algebraic_closure_Q t y ι m (max (c₀ - a) ((Fintype.card τ + 1) * m)) b g ∧ g ∈ ∏ i, V.map (ι i).toLinearMap) ∧
      set_indicator_representation W t y m (e * l) fun p _ C J => ∀ F n, degree_bound_structure W y ρ E V K p C J F n → valuation_determinant_bounds W ι p (submodule_filter_set W V p (F a)) M := fun a => by
    induction a with
    | zero =>
      refine ⟨M₀, a1, fun g q => ⟨(a3 g q).mono (le_max_left _ _) subset_rfl, Finset.prod_le_prod' (fun i _ => Submodule.map_mono bounded_degree_exponent_type_polynomial_vanishing_cardinality_bo) (a2.le (Submodule.subset_span q))⟩, ?_⟩
      filter_upwards [(main_theorem_chain_3_main_implication_chains M₀ perm_invariant_family_pointwise a1).1 E bounded_degree_exponent_type_polynomial_vanishing_cardinality_bo a2] with p h _ C j J _ _ _ F n q
      rw [q.1]
      exact h
    | succ a ih =>
      obtain ⟨M, u1, primrec_snd_unpair, witt_vector_generator_root_height_bounds_3_2⟩ := ih
      obtain ⟨M', v1, v2, v3⟩ := (main_theorem_chain_3_main_implication_chains M perm_invariant_family_pointwise u1).2 m m1 (e * l) ρ _ lb b K 𝒦 (t₀.trans (hb ▸ subset_union_left)) finite_vanishing_set_exists cone_indep_bounds primrec_snd_unpair
      refine ⟨M', v1, fun g q => ⟨(v2 g q).1.mono (by omega) subset_rfl, (v2 g q).2⟩, ?_⟩
      filter_upwards [witt_vector_generator_root_height_bounds_3_2, v3] with p h h' _ C j J c1 c2 matrix_divisibility_implies_subspace_preservation F n q
      exact h' C j J c1 c2 matrix_divisibility_implies_subspace_preservation _ (q.2 a).1 _ (q.2 a).2.2.1 _ (q.2 (a + 1)).2.2.1 (q.2 a).2.2.2.1 (h C j J c1 c2 matrix_divisibility_implies_subspace_preservation F n q)
  obtain ⟨M, u1, primrec_snd_unpair, witt_vector_generator_root_height_bounds_3_2⟩ := it (c₀ + ρ)
  refine ⟨M, u1, fun g q => ⟨(primrec_snd_unpair g q).1.mono (by omega) subset_rfl, (primrec_snd_unpair g q).2⟩, ?_⟩
  filter_upwards [witt_vector_generator_root_height_bounds_3_2, ex] with p h h' pm
  obtain ⟨_, C, j, J, F, n, c1, c2, matrix_divisibility_implies_subspace_preservation, q, gb_result⟩ := h' pm
  change valuation_determinant_bounds W ι p (G p) M
  rw [gb_result, ← (q.2 _).2.2.2.2 (Nat.le_add_left ρ c₀)]
  exact h C j J c1 c2 matrix_divisibility_implies_subspace_preservation F n q
end derivation_approximation_framework
