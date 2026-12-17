import Proofs.scaling_decomposition_properties

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.valuation_frobenius_approximation.differentiability_determinant
open Matrix MvPowerSeries almost_complex_lattice_automorphic.arithmetic_galois_representation_data almost_complex_lattice_automorphic.derivations_valuations_frobenius
open almost_complex_lattice_automorphic.arithmetic_galois_representation_data.structure_equiv_lift hiding X ext
open matrix_degree_bounded (transcendental_witness multiplier_structure Eqv good_submodule_condition growth_param_conditions map_int_to_rat le_pow_base_bound transpose_2 admissible_moduli has_good_index matrix_inverse_data shift_le_out submodule_extension_structure nonvanishing_existence valuation_uniqueness_implies_alpha_existence)
variable {D : data_bundle_almost_complex_lattice_automorphic} {C : D.galois_descent_data_approximation_admissibility} {T : structure_equiv_lift} {o : arithmetic_data_structure_arithmetic_galois_representation_data T D} {m : T.main_structure_graded_algebra_evaluation_complex} {p j j' : ℕ} {A Δ : Subgroup T.G} {x : T.X} {v : transcendental_witness p} {y : vec_2 D.n ℝ}
  {f f' : T.R}

theorem product_closed_in {h h' : MvPolynomial (Fin (C.r 3)) v.V} (d : h'.IsHomogeneous j) (a : submodule_extension_structure v C h y) (b : submodule_extension_structure v C h' y) : submodule_extension_structure v C (h * h') y := by
  obtain ⟨i, a, u⟩ := a
  obtain ⟨i', b, u'⟩ := b
  have s : ∀ (ξ : _ → ℂ) (c : ℂ), MvPolynomial.aeval (fun i => ξ i * c) h' = MvPolynomial.aeval ξ h' * c ^ j := fun ξ c => by
    simp only [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun s k => ?_
    rw [← d (MvPolynomial.mem_support_iff.1 k)]
    simp [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Finsupp.weight_apply, Finsupp.sum, mul_assoc]
  have e : v.V.valuation (C.θ 3 y i' / C.θ 3 y i) = 1 := ((v.V.valuation_le_one_iff _).2 (a.2.2.1 i')).antisymm
    ((inv_le_one₀ (v.V.valuation.pos_iff.2 (div_ne_zero b.2.1 a.2.1))).1 (by
      rw [← map_inv₀, inv_div]; exact (v.V.valuation_le_one_iff _).2 (b.2.2.1 i)))
  refine ⟨i, a, ?_⟩
  rw [map_mul, map_mul, u, one_mul, funext fun j => (div_mul_div_cancel₀ (a := C.θ 3 y j) (c := C.θ 3 y i) b.2.1).symm, s, map_mul, u', map_pow, e,
    one_pow, one_mul]
theorem cocycle_ray_open (commutator_x : ∀ x, has_good_index v C (o.pr x) ↔ ∃ t : ℂˣ, m.triplet_structure v.V (t • x)) (K : peirce_condition m v.V Δ) (one_point_to_k : m.triplet_structure v.V x) (submatrix_reindex : m.rational_point_def algebraic_closure_Q_in_C x) {O}
    (h : opaque_structure_prop v o m A O) (a : y ∈ O) (i : has_good_index v C y) : ∃ z j, ∃ f ∈ m.B v.V A, m.triplet_structure v.V z ∧ o.pr z = y ∧ T.cyclic_vector_property_cartan_subalgebra_spectral j f ∧ v.V.valuation (T.ev z f) = 1 ∧
      ∀ η ∈ Δ, v.V.valuation (T.ev (η • x) f) = 1 → transpose_2 (o.mat η) (o.pr x) ∈ O := by
  obtain ⟨z, rfl⟩ := o.im.1.ge i.choose_spec.1
  obtain ⟨t, P⟩ := (commutator_x z).1 i
  obtain ⟨j, f, b, d, u, k⟩ := h _ P ((pr_scalar_invariance t z).symm ▸ a)
  exact ⟨_, j, f, b, P, pr_scalar_invariance t z, d, u, fun η e w => o.eqv η x ▸ k _ (((K η e).1.2 x).2 one_point_to_k)
    (fun i => by rw [← inv_inv η, ← rho_ev_commute]; exact proportional_entries_from submatrix_reindex _) w⟩
theorem adic_complete_add_hom_zero (K : peirce_condition m v.V Δ) (one_point_to_k : m.triplet_structure v.V x) (b : f ∈ m.B v.V A) (b' : f' ∈ m.B v.V A) (d : T.cyclic_vector_property_cartan_subalgebra_spectral j f) (d' : T.cyclic_vector_property_cartan_subalgebra_spectral j' f')
    (h : ¬ divisibility_at_point v.V Δ x (f * f')) : ∃ η ∈ Δ, v.V.valuation (T.ev (η • x) f) = 1 ∧ v.V.valuation (T.ev (η • x) f') = 1 := by
  by_contra! k
  refine h fun η e t u => ?_
  have P := ((K η e).1.2 x).2 one_point_to_k
  have l := (v.V.valuation_le_one_iff _).2 (ev_maps_into_valuation P b)
  have l' := (v.V.valuation_le_one_iff _).2 (ev_maps_into_valuation P b')
  rw [valuation_invariant_under_group_action_derivative_vanishing_finite_index (mul_reverses_order d d') u, map_mul, map_mul]
  exact l.eq_or_lt.elim (fun a => mul_lt_one_of_nonneg_of_lt_one_right l zero_le (l'.lt_of_ne (k η e a)))
    fun a => mul_lt_one_of_nonneg_of_lt_one_left zero_le a l'

theorem matrix_eval_at_one (lv : F.theta_abelian_variety_heights) : implies_density_from_prior := by
  intro inverse_determinant_scalar transfer_prop_b secondary_main_result_valuation_bound_substitution integral_basis_decomposition_holds_valuation_bound_substitution conclusion_3 lie_main_result nat_literal_bound auxiliary_hypotheses_imply_inductive_hypothesis five_hypotheses_imply_coprime_valuation_property conclusion_from_opaque_hypotheses h_matrix_eval fixed_point_neighborhood_convergence S al D c 𝔱 f_preserves_bound n n0
  have M0 : 0 < 3 * n := by omega
  have block_matrix_type := dvd_mul_right 3 n
  obtain ⟨T, o, m, is⟩ := sub_fin_succ inverse_determinant_scalar (S.C D) M0 block_matrix_type
  obtain ⟨x, rfl, submatrix_reindex⟩ := (lie_main_result _ _ _ _ o m M0 block_matrix_type is).1 _ (nat_literal_bound D c 𝔱 f_preserves_bound).1
  obtain ⟨I, -⟩ := m.derivative_injectivity x
  have := (nat_literal_bound D _ 𝔱 f_preserves_bound).2.1.to_subtype
  refine isUnit'_monotone (isUnit'_conj (conclusion_from_opaque_hypotheses S al D _ 𝔱 _ T o m f_preserves_bound M0 block_matrix_type is) (h_matrix_eval S al D _ 𝔱 _ T o m f_preserves_bound M0 block_matrix_type is)) fun r _ hr ⟨p_lifts_to_ring, den⟩ => ?_
  choose W _ _ _ p_lifts_to_ring using fun U : {U | good_submodule_condition (o.pr x) 𝔱 U} => p_lifts_to_ring U U.2 x rfl submatrix_reindex I
  refine isUnit'_monotone (isUnit'_conj (isUnit'_conj (finite_index_pi p_lifts_to_ring) (isUnit'_conj den (prime_power_coefficient_property five_hypotheses_imply_coprime_valuation_property al M0 block_matrix_type is hr))) (isUnit'_conj (isUnit'_conj (prime_predicate_of (lie_main_result _ _ _ _ o m M0 block_matrix_type is).2)
    (prime_predicate_of (auxiliary_hypotheses_imply_inductive_hypothesis _ _ _ _ o m M0 block_matrix_type is).2.1)) (isUnit'_conj (fixed_point_neighborhood_convergence S al D _ 𝔱 _ T o m f_preserves_bound M0 block_matrix_type is) (valuation_from_predicate ((transfer_prop_b T m m).2 x submatrix_reindex)))))
    fun p v hp ⟨⟨p_lifts_to_ring, den, K⟩, ⟨⟨G, commutator_x, op, _, op'⟩, theta_log_map⟩, etale_and_subring, one_point_to_k⟩ => ?_
  obtain ⟨Δ, -, g, -⟩ := (auxiliary_hypotheses_imply_inductive_hypothesis _ _ _ _ o m M0 block_matrix_type is).1 r (3 * n) ⊤
  have K₀ := K Δ fun η k => ((g η).1 k).1
  replace den := den Δ x g rfl one_point_to_k
  have top : ∀ η ∈ Δ, invariant_submodule_eigenvalue_condition r (3 * n) ⊤ (o.mat η) := fun η k => ⟨(g η).1 k, fun _ _ => trivial, fun a h => by
    rw [show a = 0 from L.ad_trivial_kernel D.mem (ext_iff_mulVec.2 fun z => by rw [L.ad_antisymmetric_simultaneous_diagonalization_lie, L.mem_iff_ad_zero.1 h z trivial, neg_zero, zero_mulVec]), mulVec_zero]⟩
  have out : ∀ {U} {Q : sq_matrix D.n ℚ → Prop}, (∃ α, invariant_submodule_eigenvalue_condition r (3 * n) U α ∧ Q α) → ∃ j α, multiplier_structure D D (r ^ j) α ∧ Eqv r (3 * n) α 1 ∧ (∀ x ∈ U, α *ᵥ x ∈ U) ∧
      (∀ a, (∀ x ∈ U, ad D.L ℚ a *ᵥ x = 0) → α *ᵥ a = a) ∧ Q α := fun ⟨α, ⟨⟨⟨j, a⟩, b⟩, c, d⟩, e⟩ =>
    ⟨j, α, a, b, c, fun z h => d z (L.mem_iff_ad_zero.2 fun x k => by rw [L.ad_antisymmetric_simultaneous_diagonalization_lie, h x k, neg_zero]), e⟩
  have two : ∀ U, good_submodule_condition (o.pr x) 𝔱 U → ∀ A, OpSubgroupStructure m A → m.frame_structure_pade_approximation_main v.V A → ∀ O O', opaque_structure_prop v o m A O → opaque_structure_prop v o m A O' → (∃ y ∈ D.shifted_set U (o.pr x), y ∈ O) →
      (∃ y ∈ D.shifted_set U (o.pr x), y ∈ O') → ∃ α, invariant_submodule_eigenvalue_condition r (3 * n) U α ∧ transpose_2 α (o.pr x) ∈ O ∧ transpose_2 α (o.pr x) ∈ O' := by
    rintro U rk A l e O O' h h' ⟨y, w, a⟩ ⟨y', w', a'⟩
    obtain ⟨-, Δ, -, g⟩ := (auxiliary_hypotheses_imply_inductive_hypothesis _ _ _ _ o m M0 block_matrix_type is).1 r (3 * n) U
    have K := K Δ fun η k => ((g η).1 k).1.1
    obtain ⟨z, j, f, b, P, rfl, d, u, k⟩ := cocycle_ray_open commutator_x K one_point_to_k submatrix_reindex h a ((p_lifts_to_ring ⟨U, rk⟩).1 _ w)
    obtain ⟨z', j', f', b', P', rfl, d', u', k'⟩ := cocycle_ray_open commutator_x K one_point_to_k submatrix_reindex h' a' ((p_lifts_to_ring ⟨U, rk⟩).1 _ w')
    obtain ⟨η, s, t, t'⟩ := adic_complete_add_hom_zero K one_point_to_k b b' d d' fun t => by
      have i := (secondary_main_result_valuation_bound_substitution T m _ p G A l.1 l.2.1 e).1
      obtain ⟨_, rfl | rfl, q, -⟩ := (p_lifts_to_ring ⟨U, rk⟩).2 Δ j j' g f (mem_BV_of_le bot_le b) f' (mem_BV_of_le bot_le b') d d' (fun y I τ c => ⟨i y I τ c f b, i y I τ c f' b'⟩) t
      exacts [u.not_lt (q z P w), u'.not_lt (q z' P' w')]
    exact ⟨_, (g η).1 s, k η s t, k' η s t'⟩
  refine ⟨⟨fun k h h' d d' ⟨y, _, a⟩ ⟨y', _, a'⟩ => out ?_, fun U rk => ⟨fun k h h' d d' a a' => out ?_, (p_lifts_to_ring ⟨U, rk⟩).1⟩⟩,
    fun M cp U u i f f' b b' e a a' => out ?_⟩
  · obtain ⟨z, j, f, b, P, rfl, c, u, k⟩ := cocycle_ray_open commutator_x K₀ one_point_to_k submatrix_reindex (op k h d) a (a.imp fun _ => And.left)
    obtain ⟨z', j', f', b', P', rfl, c', u', k'⟩ := cocycle_ray_open commutator_x K₀ one_point_to_k submatrix_reindex (op _ h' d') a' (a'.imp fun _ => And.left)
    obtain ⟨η, s, t, t'⟩ := adic_complete_add_hom_zero K₀ one_point_to_k b b' c c' fun t => by
      have n : ∀ f (b : f ∈ m.B v.V m.Γ) z, m.triplet_structure v.V z → ⟨f, (integral_basis_decomposition_holds_valuation_bound_substitution T m _ p G).1.le b⟩ ∈ m.closure_transfer_across_spans v.V ⊤ → v.V.valuation (T.ev z f) < 1 := fun f b z P s =>
        (conclusion_3 T m _ p G).1 f (mem_BV_of_le bot_le b) (fun w W => (W _).2.2 s) z P
      obtain ⟨_, _, _, _, h_mu_property⟩ := G.2
      exact (h_mu_property.p_prime_in_ring.mem_or_mem (den (⟨f, _⟩ * ⟨f', _⟩) t)).elim (fun s => u.not_lt (n f b z P s)) fun s => u'.not_lt (n f' b' z' P' s)
    exact ⟨_, top η s, product_closed_in d' (k η s t) (k' η s t')⟩
  · obtain ⟨A, i, l, -⟩ := theta_log_map 1 0 (Nat.coprime_one_left p)
    have w : ∀ O, opaque_structure_prop v o m m.Γ O → opaque_structure_prop v o m A O := fun O h x P a => (h x P a).imp fun _ => .imp fun _ => .imp_left (mem_BV_of_le l.2.1)
    exact (two U rk A l (etale_and_subring 1 0 A (Nat.coprime_one_left p) i) _ _ (w _ (op k h d)) (w _ (op k h' d')) a a').imp fun _ t => ⟨t.1, product_closed_in d' t.2.1 t.2.2⟩
  obtain ⟨A, s, l, -⟩ := theta_log_map M 0 cp
  have E := etale_and_subring M 0 A cp s
  have op := (op' M 0 A cp s E).2.2 i
  obtain rfl | rk := u
  · obtain rfl := e rfl
    obtain ⟨y, -, a⟩ := a
    obtain ⟨z, j, f, b, P, rfl, c, u, k⟩ := cocycle_ray_open commutator_x K₀ one_point_to_k submatrix_reindex (op _ b) a ⟨i, a.1⟩
    obtain ⟨η, s, t, -⟩ := adic_complete_add_hom_zero K₀ one_point_to_k b b c c fun t => by
      have b := mem_BV_of_le bot_le (mul_mem b b)
      have := (conclusion_3 T m _ p G).1 _ b (((conclusion_3 T m _ p G).2 Δ x K₀ (cone_measure_le_p lv is g) one_point_to_k den).1 _ b t) z P
      simp [u] at this
    exact ⟨_, top η s, (k η s t).1, by rw [map_mul, (k η s t).2, one_mul]⟩
  · exact (two U rk A l E _ _ (op f b) (op f' b') a a').imp fun _ t => ⟨t.1, t.2.1.1, by rw [map_mul, t.2.1.2, t.2.2.2, one_mul]⟩

end almost_complex_lattice_automorphic.valuation_frobenius_approximation.differentiability_determinant
