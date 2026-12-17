import Proofs.adic_topology_derivation_transfer

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.pade_approximation_main.N
open Matrix filtration_structure_module_map_teichmuller_2 filtration_structure_module_map_teichmuller_2.filtration_structure_filtration_weight_decomposition filtration_structure_module_map_teichmuller_2.K
open matrix_degree_bounded (multiplier_structure transpose_2 le_pow_base_bound Over)
open MvPolynomial (eval₂Hom)
variable {D : data_bundle_almost_complex_lattice_automorphic} {𝒞 : D.galois_descent_data_approximation_admissibility} {p : ℕ} [Fact p.Prime] {e : p_adic_data_structure D 𝒞 p} {L L' L'' d : ℕ} {a : partition_data e L} {b : partition_data e L'} {c : partition_data e L''}
  {α β : sq_matrix D.n ℚ} {T : p_ring e} (κ : X.hensel_lift_structure e)
include κ

theorem over_composition_adic_topology_tale_lifting (ha : a ∈ e.𝒜 L) (l : 3 ∣ L) {η g θ h} (o : Over c a η g α) (o' : Over a b θ h β) :
    Over c b (η.comp θ) (GeneralLinearGroup.map η h * g) (β * α) := by
  obtain ⟨φ, u⟩ := modulus_exponent_shifted.lift_existence_hensel_lift_isometry_admissibility_2 e ha
  rw [matrix_degree_bounded.Over, show (GeneralLinearGroup.map η h * g).1 = h.1.map η * g.1 from rfl]
  refine ⟨fun i => ?_, (X.is_unit_iff_eval_eq e.toapprox_condition_A).2 (relation_mul_limit_integral_valuation (quotient_ker_map_first (X.over_implies_mu_bound o') η) (X.over_implies_mu_bound o)), fun x => (one_smul _ _).trans
    (e.hH.2.1 ▸ (bounded_mul_F (map_weight_support_and_adic_conditions_3 (X.over_implies_top_bound o') η) (X.over_implies_top_bound o)).1.2 x), fun x y E h => ?_⟩
  · have := almost_complex_lattice_automorphic.weight_decomposition_data.flat_mul_right (X.over_implies_valuation_compat o (.id _) φ i) (under_ring_homomorphism (modulus_exponent_shifted.lift_trivial_congruence e ha u) o' ⟨c.list_to_fin_function, c.exists_compl_x⟩ η φ (.id _) (c.d i))
    rw [← e.hH.2.1, ← X.cluster_set_def (a := c) i]
    exact this
  · obtain ⟨F, F', u, u', v⟩ := o.2.2.2 x y E h
    obtain ⟨F'', w, w'⟩ := X.pullback_existence_sieve_and_relation_foundation κ.p_gt_three l o' u'
    rw [Nat.cast_one, one_smul] at v
    refine ⟨F, F'', u, hom_composition_action β α y ▸ w, ?_⟩
    rw [Nat.cast_one, one_smul, mul_integral_extension_automorphism_4, ← Matrix.mul_assoc, w', Matrix.mul_assoc, v, ← Matrix.mul_assoc]
    exact congrArg (· * F) (Matrix.map_mul (f := e.w.V.subtype.comp x)).symm
theorem block_to_move_alt {M N : ℕ} {b : partition_data e (3 * M)} (ha : a ∈ e.𝒜 L) (hb : b ∈ e.𝒜 _) (countable_mv_polynomial : M.Coprime p) (cd : d.Coprime p) (h : multiplier_structure D D d β)
    (cN : N.Coprime p) (l : L ∣ 3 * N) (l' : M * d ^ 2 ∣ N) {ξ index_map_2 y E E'} (o : a.is_pull_family (e.ι.comp ξ) y E) (o' : b.is_pull_family index_map_2 (transpose_2 β y) E') :
    ∃ c ∈ e.𝒜 (3 * N), ∃ η g η' g', ∃ ζ : c.R →+* e.W, ∃ E₁, Over c a η g 1 ∧ Over c b η' g' β ∧ ζ.comp η = ξ ∧
      (e.ι.comp ζ).comp η' = index_map_2 ∧ c.is_pull_family (e.ι.comp ζ) y E₁ := by
  obtain ⟨b₁, m₁, x₁, η₁, g₁, ⟨_, u₁⟩, rfl, o₁⟩ := e.full_system_cond.image_set_under_morphism M d β y b hb index_map_2 E' countable_mv_polynomial cd h (X.relation_implies_domain_membership o) o'
  obtain ⟨b₂, m₂, x₂, η₂, g₂, ⟨_, sum_problem_instance_parameters⟩, rfl, o₂⟩ := e.full_system_cond.up _ N (mul_assoc 3 M _ ▸ mul_dvd_mul_left 3 l') cN b₁ m₁ _ y _ u₁
  obtain ⟨a₂, m₃, x₃, η₃, g₃, ⟨_, u₃⟩, t, tolerance_epsilon⟩ := e.full_system_cond.up _ N l cN a ha _ y _ o
  obtain ⟨c, m, η, η', g, g', ζ, v, v', rfl, rfl, E₁, u⟩ := e.full_system_cond.meet _ a₂ m₃ b₂ m₂ _ _ y _ _ u₃ sum_problem_instance_parameters
  have v := over_composition_adic_topology_tale_lifting κ m₃ (dvd_mul_right _ _) v tolerance_epsilon
  have v' := over_composition_adic_topology_tale_lifting κ m₂ (dvd_mul_right _ _) v' (over_composition_adic_topology_tale_lifting κ m₁ ((dvd_mul_right _ _).mul_right _) o₂ o₁)
  simp only [mul_one] at v v'
  obtain ⟨ζ, rfl⟩ := κ.factor_through m ha v t
  exact ⟨c, m, _, _, _, _, ζ, E₁, v, v', RingHom.ext fun f => inclusion_map_injective_pade_approximation_main _ (DFunLike.congr_fun t f), rfl, u⟩
variable (ha : a ∈ e.𝒜 L) (hb : b ∈ e.𝒜 L') {η g} (o : Over a b η g β)
include ha hb o
theorem prime_eta_induces_etale_map : induces_etale_map_mod_p p η := tale_morphism_from_jacobian_unit ⟨a.list_to_fin_function, a.exists_compl_x⟩ a.etale_and_subring ⟨b.list_to_fin_function, b.exists_compl_x⟩ b.etale_and_subring a.dt (κ.twisted_discriminant ha hb o)
theorem eval2_hom_prime_property (g_inverse_lipschitz : p_henselian_dual_basis) {x : a.R →+* T.S} {f : _ → a.R} (t : ∀ i, x (f i) = T.t i) : induces_etale_map_mod_p p (eval₂Hom T.j fun i => x (η (b.t i))) := by
  obtain ⟨-, δ, d1, -, d3⟩ := g_inverse_lipschitz p _ _ T (option_degree_weight κ.leaf_2 _)
  have k : ∀ f : Fin e.s.m → a.R, (of fun i l => δ i (x (f l))) = (of fun i l => δ i (x (a.t l))) * x.mapMatrix (of fun j l => a.d j (f l)) :=
    fun f => Matrix.ext fun i l => (is_evaluation_lift_propagation ha T.pad.2.toIsHausdorff x _ _).trans (by simp [Matrix.mul_apply])
  refine d3 _ ?_
  rw [k, det_mul, ← x.map_det]
  exact (isUnit_det_of_right_inverse ((k f).symm.trans (Matrix.ext fun i l => (congrArg _ (t l)).trans ((d1 i).2 l)))).mul
    ((κ.twisted_discriminant ha hb o).map x)
omit κ ha hb o

theorem matrix_image (leaf_2 : loc_global_hypotheses) (quarter_min : theta_functoriality) (e1 : p_henselian_ring_conditions) (g_inverse_lipschitz : p_henselian_dual_basis) : hypothesis_pairwise := (main_structure_holds leaf_2).mono fun {D _ p _} e κ M countable_mv_polynomial a ha M' cM' b hb => by
  have w := option_degree_weight leaf_2 e.toLoc
  refine ⟨fun η g β U x ⟨d, cd, h⟩ o nb => ⟨prime_eta_induces_etale_map κ ha hb o, (map_weight_support_and_adic_conditions_3 (X.over_implies_top_bound o) x).1, quotient_ker_map_first (X.over_implies_mu_bound o) x,
    (modulus_exponent_shifted.lift_existence_hensel_lift_isometry_admissibility_2 e ha).elim fun _ l => under_ring_homomorphism (modulus_exponent_shifted.lift_trivial_congruence e ha l) o U.pad x,
    fun B _ φ z G G' P l u v => κ.via_composition ha P l hb cd h o u v, fun z j => ?_⟩,
    fun β U V x x' y E E' z s z' s' ⟨d, cd, h⟩ nb alg_indep_tactic u u' M₀ c₀ => ?_⟩
  · obtain ⟨y, E, u⟩ := nb.2 z j
    obtain ⟨E', u', v⟩ := X.pullback_existence_sieve_and_relation_foundation κ.p_gt_three (dvd_mul_right _ _) o u
    exact ⟨y, E, E', u, u', v⟩
  have cN := (countable_mv_polynomial.mul_left c₀).mul_left (cM'.mul_left (cd.pow_left 2))
  obtain ⟨c, m, η, g, η', g', ζ, E₁, o, o', t, t', v⟩ := block_to_move_alt κ (ξ := z.comp x) ha hb cM' cd h cN
    (mul_dvd_mul_left 3 ((dvd_mul_right _ _).mul_right _)) (dvd_mul_left _ _) u u'
  obtain ⟨B, y₀, opaque_satisfies_relation_at_tau, q⟩ := base_three_property_automorphism_valuation_transfer (W := e.W) quarter_min w.1 ⟨b.list_to_fin_function, b.exists_compl_x⟩ b.etale_and_subring
  obtain ⟨π₀, ⟨rfl, j₀⟩, -⟩ := q _ V.j x' V.pad.2
  obtain ⟨B₁, _, i₁, y₁, P₁, f₁, k₁, r₁⟩ := quarter_min p _ _ U.S η w.1 ⟨c.list_to_fin_function, c.exists_compl_x⟩ (prime_eta_induces_etale_map κ m ha o) x U.pad.1
  obtain ⟨w₁, ⟨rfl, rfl⟩, -⟩ := r₁ _ z ζ w.2.1.2 t
  obtain ⟨π₁, ⟨k, j₁⟩, -⟩ := q _ (i₁.comp U.j) (y₁.comp η') P₁.2
  obtain ⟨B₂, _, i₂, y₂, P₂, f₂, k₂, r₂⟩ := quarter_min p _ _ B₁ π₀ w.1 V.pad ((g_inverse_lipschitz p _ _ B w).1 V π₀
    ⟨j₀, fun i => (congrArg π₀ (opaque_satisfies_relation_at_tau i)).symm.trans (alg_indep_tactic.1 i)⟩) π₁ P₁.1
  obtain ⟨w₂, ⟨rfl, rfl⟩, -⟩ := r₂ _ w₁ z' w.2.1.2 ((q _ (.id _) ((z'.comp π₀).comp y₀) w.2.1.2).unique ⟨rfl, (congrArg z'.comp j₀).trans s'⟩
    ⟨(congrArg w₁.comp k).trans (RingHom.ext fun f => inclusion_map_injective_pade_approximation_main _ (DFunLike.congr_fun t' f)), (congrArg w₁.comp j₁).trans s⟩)
  obtain ⟨T, π, w₃, hm, good_dim, rfl⟩ := swap_sum_components (U := U.up _ P₂ (f₁.comp f₂)) w e1 w.2.1.2 w.2.2.1.isPrime w₂
  have k₁ := congrArg (π.comp i₂).comp k₁
  have k₃ := (congrArg (π.comp i₂).comp k).symm.trans (congrArg (fun f => (π.comp f).comp y₀) k₂).symm
  have t : ∀ i, (π.comp i₂).comp y₁ (η (a.t i)) = T.t i := fun i =>
    (DFunLike.congr_fun k₁ _).trans ((congrArg (π.comp (i₂.comp i₁)) (nb.1 i)).trans (hm.2 i))
  refine ⟨_, cN, (dvd_mul_left _ _).mul_right _, c, m, η, g, η', g', E₁, T, π.comp (i₂.comp i₁), π.comp y₂, (π.comp i₂).comp y₁, w₃,
    (hm.pair_element w₃).symm.trans s, o, o', hm, good_dim, ?_, ?_, eval2_hom_prime_property κ m m X.over_refl_id g_inverse_lipschitz t, k₁, k₃, rfl, rfl, v⟩
  · exact (congrArg (π.comp y₂).comp j₀).symm.trans ((congrArg (fun f => (π.comp f).comp B.j) k₂).trans
      ((congrArg (π.comp i₂).comp j₁).trans hm.1))
  · convert eval2_hom_prime_property κ m hb o' g_inverse_lipschitz t using 3 with i
    exact ((DFunLike.congr_fun k₃ _).trans (congrArg (π.comp y₂) (alg_indep_tactic.1 i))).symm

end almost_complex_lattice_automorphic.pade_approximation_main.N
