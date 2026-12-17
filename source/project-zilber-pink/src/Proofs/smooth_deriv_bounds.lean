import Proofs.integral_valuation_subring_3
import Proofs.big_o_pointwise_bounds
import Proofs.norm_ratio_exp_decay_bounds
set_option autoImplicit false
noncomputable section

namespace almost_complex_lattice_automorphic.schwarz_vanishing_approximation.Q
open Matrix Complex Filter Topology Asymptotics MvPolynomial
open frobenius_lift_framework (integrated)
open W (structure_ambient_group_axioms Le)
open almost_complex_lattice_automorphic.group_action_analytic_solution (chart_data_structure)
open almost_complex_lattice_automorphic.matrix_entrywise_analytic_complex_structure_analytic_matrices (fiber_set_bounded_dependence_structure integer_cast_bound_at_level image_density_property)
open almost_complex_lattice_automorphic.matrix_entrywise_analytic_complex_structure_analytic_matrices.P (symplectic_family_condition action_composition_group_action_height_bounds_2 gl_rep_one group_action_preserves_subset vector_x int_matrix_mul_compat_complex analytic_on_chart_iff analytic_implies_continuous_galois_analytic_approximation evaluation_map_well_defined)
open Z.covering_condition_weight_decomposition_proximity (gamma_in_level3_implies_L_property block_matrix_theta_preservation theta_eq_smul)
open transcendence_flatness_framework.P (componentwise_preserves_property)
variable {D : data_bundle_almost_complex_lattice_automorphic} {f g : vec_2 D.n ℝ → ℂ} {x : vec_2 D.n ℝ} {m m' : ℕ} {ι κ : Type}

theorem hasDeriv_mul (a : integrated D f x m) (b : integrated D g x m') : integrated D (fun y => f y * g y) x (m + m') :=
  (IsBigO.mul a b).congr_right fun _ => (pow_add _ _ _).symm
theorem hasDeriv_zero_of_continuous (a : ContinuousWithinAt f D.X x) : integrated D f x 0 := (a.tendsto.isBigO_one ℝ).congr_right fun _ => (pow_zero _).symm
theorem hasDeriv_finset_prod (t : Finset ι) {F : ι → vec_2 D.n ℝ → ℂ} (h : ∀ i ∈ t, integrated D (F i) x m) :
    integrated D (fun y => ∏ i ∈ t, F i y) x (t.card * m) :=
  (IsBigO.finsetProd h).congr_right fun _ => by rw [Finset.prod_const, ← pow_mul, mul_comm]
theorem hasDeriv_pow (a : integrated D f x m) (r : ℕ) : integrated D (fun y => f y ^ r) x (r * m) :=
  (IsBigO.pow a r).congr_right fun _ => by rw [← pow_mul, mul_comm]
theorem hasDeriv_finset_prod_one_factor (t : Finset ι) {F : ι → vec_2 D.n ℝ → ℂ} (h : ∀ i ∈ t, ContinuousWithinAt (F i) D.X x) {i : ι} (q : i ∈ t)
    (a : integrated D (F i) x m) : integrated D (fun y => ∏ i ∈ t, F i y) x m := by
  classical
  exact (hasDeriv_mul a (hasDeriv_finset_prod (t.erase i) fun j e => hasDeriv_zero_of_continuous (h j (Finset.mem_of_mem_erase e)))).congr_left
    fun y => Finset.mul_prod_erase t (F · y) q
theorem hasDeriv_linear_map {D₀ : data_bundle_almost_complex_lattice_automorphic} (A : Matrix (Fin D.n) (Fin D₀.n) ℝ) (h : ∀ y ∈ D₀.X, A *ᵥ y ∈ D.X) {x : vec_2 D₀.n ℝ}
    (a : integrated D f (A *ᵥ x) m) : integrated D₀ (fun y => f (A *ᵥ y)) x m :=
  (IsBigO.comp_tendsto a (A.mulVecLin.toContinuousLinearMap.continuous.continuousWithinAt.tendsto_nhdsWithin h)).trans
    ((A.mulVecLin.toContinuousLinearMap.differentiableAt.isBigO_sub.mono nhdsWithin_le_nhds).norm_norm.pow m)
theorem smooth_local_division (c : chart_data_structure D) {a b : ι → vec_2 D.n ℝ → ℂ} (ha : ∀ i, D.smooth_decay_condition (a i)) (hb : ∀ i, D.smooth_decay_condition (b i))
    (n : ∀ x ∈ D.X, ∃ i, b i x ≠ 0) (e : ∀ x ∈ D.X, ∀ i, f x * b i x = a i x) : D.smooth_decay_condition f := (analytic_on_chart_iff c).2 fun v h => by
  obtain ⟨i, z⟩ := n _ (c.bij.1 v h).1
  have d : DifferentiableWithinAt ℂ (fun v => a i (c.pt v) / b i (c.pt v)) c.Ω v := by
    simp only [div_eq_mul_inv]
    exact ((analytic_on_chart_iff c).1 (ha i) v h).mul (((analytic_on_chart_iff c).1 (hb i) v h).inv z)
  exact d.congr_of_eventuallyEq
    (((((analytic_on_chart_iff c).1 (hb i) v h).continuousWithinAt.tendsto.eventually_ne z).and eventually_mem_nhdsWithin).mono
      fun w q => eq_div_of_mul_eq q.1 (e _ (c.bij.1 w q.2).1 i)) (eq_div_of_mul_eq z (e _ (c.bij.1 v h).1 i))
variable [Fintype κ] {θ : vec_2 D.n ℝ → κ → ℂ} {B : ℝ} {w : ℕ}
theorem smooth_bounded_by (t : ∀ i, (fun y => θ y i) ∈ D.tempered_analytic_functions) (h : D.smooth_decay_condition f) (l : ∀ x ∈ D.X, Le B w (f x) (θ x)) : f ∈ D.tempered_analytic_functions := by
  obtain ⟨A, e, -, b⟩ := block_matrix_theta_preservation t
  refine ⟨h, Real.exp B * A ^ w, e * w, fun y hy => ((l y hy).2 (.refl ℂ)).trans ?_⟩
  rw [mul_assoc, pow_mul, ← mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (b y hy) w) (Real.exp_pos _).le
theorem cons_zero_extend (le_H_plus_one_times_pi : F.gram_matrix_determinant) (t : ∀ i, (fun y => θ y i) ∈ D.tempered_analytic_functions) {P : Polynomial (MvPolynomial κ ℂ)} (h : P.Monic) :
    {φ : D.X → ℂ | (∃ f ∈ D.tempered_analytic_functions, (fun x : D.X => f x) = φ) ∧ ∀ x : D.X, P.eval₂ (eval (θ x)) (φ x) = 0}.Finite := by
  let T : Subalgebra ℂ (D.X → ℂ) := (symplectic_family_condition D).map (Pi.algHom ℂ _ fun x : D.X => Pi.evalAlgHom ℂ _ x.1)
  haveI : Nonempty D.X := ⟨⟨_, mem_connectedComponentIn D.mem⟩⟩
  haveI : NoZeroDivisors T := ⟨by
    rintro ⟨_, a, ha, rfl⟩ ⟨_, b, hb, rfl⟩ e
    exact (transcendence_flatness_framework.P.divisor_x_is_variable le_H_plus_one_times_pi a ha b hb fun x q => congrFun (congrArg Subtype.val e) ⟨x, q⟩).imp
      (fun z => Subtype.ext (funext fun x => z x.1 x.2)) fun z => Subtype.ext (funext fun x => z x.1 x.2)⟩
  haveI := NoZeroDivisors.to_isDomain T
  let j : MvPolynomial κ ℂ →+* T := (aeval fun i => (⟨_, _, t i, rfl⟩ : T)).toRingHom
  refine ((Polynomial.finite_setOf_isRoot (h.map j).ne_zero).image Subtype.val).subset ?_
  rintro _ ⟨⟨f, a, rfl⟩, e⟩
  refine ⟨⟨_, f, a, rfl⟩, (Polynomial.eval_map _ _).trans (Subtype.ext (funext fun x => ?_)), rfl⟩
  refine (Polynomial.hom_eval₂ P j ((Pi.evalRingHom _ x).comp T.val.toRingHom) _).trans (Eq.trans ?_ (e x))
  congr 1
  exact ringHom_ext (fun r => by simp [j]) fun i => by simp [j]

theorem residue_field_frobenius_power_identity (cn : image_density_property) (matrix_entry_bound_conjTranspose : group_action_analytic_solution.domain_topology_conditions) (property_B_monotone_in_R : matrix_entrywise_analytic_complex_structure_analytic_matrices.algebra_closure_property) (le_H_plus_one_times_pi : F.gram_matrix_determinant) : homogeneous_reduction_mod_p := by
  intro D κ _ θ N k w n B ψ t h r height_zero_real
  classical
  obtain ⟨c, -⟩ := matrix_entry_bound_conjTranspose D
  have m := fun i => smooth_bounded_by (fun i => (t i).1) (h i).1 fun _ => le_pointwise_from_family (h i).2
  have ms := fun γ (q : γ ∈ D.tag_of N) i => ((property_B_monotone_in_R D).2.2 γ (k * w) _ (gamma_in_level3_implies_L_property q)).1 (m i)
  have e0 : ∀ γ ∈ D.tag_of N, ∀ x ∈ D.X, (D.twisted_determinant (integer_cast_bound_at_level D γ) x ^ k)⁻¹ • θ (multiplicative_action_instance γ x) = θ x ∧
      ∀ i, (D.twisted_determinant (integer_cast_bound_at_level D γ) x ^ k)⁻¹ ^ w * ψ i (multiplicative_action_instance γ x) = fiber_set_bounded_dependence_structure D γ (k * w) (ψ i) x := fun γ q x hx =>
    ⟨by rw [theta_eq_smul t q hx, inv_smul_smul₀ (pow_ne_zero _ (vector_x cn (gamma_in_level3_implies_L_property q) hx).1)],
      fun i => by rw [fiber_set_bounded_dependence_structure, inv_pow, ← pow_mul, inv_mul_eq_div]⟩
  let F : gl_int D.n → Fin n → D.X → ℂ := fun γ i x => fiber_set_bounded_dependence_structure D γ (k * w) (ψ i) x
  have fin : (F '' D.tag_of N).Finite := by
    choose P p1 p2 two_pow_le_ack_three _ using fun i => (h i).2
    refine (Set.Finite.pi' fun i => cons_zero_extend le_H_plus_one_times_pi (fun i => (t i).1) (p1 i)).subset ?_
    rintro _ ⟨γ, q, rfl⟩ i
    refine ⟨⟨_, ms γ q i, rfl⟩, fun x => ?_⟩
    have := (W.countability_and_automorphisms.homogeneous_scaling_identity (RingHom.id ℂ) (fun n => (p2 i n).1) (D.twisted_determinant (integer_cast_bound_at_level D γ) x ^ k)⁻¹ _ _).trans
      (mul_eq_zero_of_right _ (two_pow_le_ack_three i _ (group_action_preserves_subset (gamma_in_level3_implies_L_property q) x.2)))
    rw [(e0 γ q x x.2).2] at this
    rw [← (e0 γ q x x.2).1]
    exact this
  choose! g g1 g2 using fun φ (q : φ ∈ fin.toFinset) => fin.mem_toFinset.1 q
  have cc : ∀ γ, ∀ δ ∈ D.tag_of N, ∀ i, ∀ x ∈ D.X, fiber_set_bounded_dependence_structure D γ (k * w) (ψ i) (multiplicative_action_instance δ x) =
      D.twisted_determinant (integer_cast_bound_at_level D δ) x ^ (k * w) * fiber_set_bounded_dependence_structure D (γ * δ) (k * w) (ψ i) x := fun γ δ q i x hx => by
    rw [fiber_set_bounded_dependence_structure, fiber_set_bounded_dependence_structure, action_composition_group_action_height_bounds_2, int_matrix_mul_compat_complex, (vector_x cn (gamma_in_level3_implies_L_property q) hx).2.1, mul_pow, ← div_div,
      mul_div_cancel₀ _ (pow_ne_zero _ (vector_x cn (gamma_in_level3_implies_L_property q) hx).1)]
  have c1 : ∀ γ γ', F γ = F γ' → ∀ δ ∈ D.tag_of N, F (γ * δ) = F (γ' * δ) := fun γ γ' e δ q => funext fun i => funext fun x =>
    mul_left_cancel₀ (pow_ne_zero _ (vector_x cn (gamma_in_level3_implies_L_property q) x.2).1) ((cc γ δ q i x x.2).symm.trans
      ((congrFun (congrFun e i) ⟨_, group_action_preserves_subset (gamma_in_level3_implies_L_property q) x.2⟩).trans (cc γ' δ q i x x.2)))
  have c2 : ∀ φ ∈ fin.toFinset, ∀ δ ∈ D.tag_of N, F (g φ * δ) ∈ fin.toFinset := fun φ a δ q =>
    fin.mem_toFinset.2 ⟨_, mul_mem (g1 φ a) q, rfl⟩
  have abs_le_one_cases : ∀ φ ∈ fin.toFinset, ∀ δ ∈ D.tag_of N, F (g (F (g φ * δ)) * δ⁻¹) = φ := fun φ a δ q => by
    rw [c1 _ _ (g2 _ (c2 φ a δ q)) _ (inv_mem q), mul_inv_cancel_right, g2 φ a]
  refine ⟨fin.toFinset.card, fun x => (∏ φ ∈ fin.toFinset, ∏ i, fiber_set_bounded_dependence_structure D (g φ) (k * w) (ψ i) x) ^ r,
    Finset.card_pos.2 ⟨_, fin.mem_toFinset.2 ⟨1, one_mem _, rfl⟩⟩, ⟨?_, fun δ q x hx => ?_⟩, fun x hx => ⟨?_, fun z => ?_,
      fun m o => hasDeriv_pow (hasDeriv_finset_prod _ fun φ a => ?_) r⟩⟩
  · exact matrix_entrywise_analytic_complex_structure_analytic_matrices.P.membership_preserved_on_X ((symplectic_family_condition D).pow_mem ((symplectic_family_condition D).prod_mem fun φ a => (symplectic_family_condition D).prod_mem (t := Finset.univ) fun i _ =>
      ms _ (g1 φ a) i) r) fun y _ => by simp only [Pi.pow_apply, Finset.prod_apply]
  · simp only [cc _ δ q _ x hx, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin, mul_pow, ← pow_mul]
    refine congrArg₂ (· * ·) (congrArg _ (by ring)) (congrArg (· ^ r) (Finset.prod_nbij' (fun φ => F (g φ * δ))
      (fun φ => F (g φ * δ⁻¹)) (fun φ a => c2 φ a δ q) (fun φ a => c2 φ a _ (inv_mem q)) (fun φ a => abs_le_one_cases φ a δ q)
      (fun φ a => by simpa only [inv_inv] using abs_le_one_cases φ a _ (inv_mem q)) fun φ a => Finset.prod_congr rfl fun i _ => ?_))
    exact (congrFun (congrFun (g2 _ (c2 φ a δ q)) i) ⟨x, hx⟩).symm
  · have := nat_pow_two_bound (le_finset_prod fin.toFinset fun φ a => le_finset_prod Finset.univ fun i _ => (congrArg₂ (Le B w) ((e0 _ (g1 φ a) x hx).2 i)
      (e0 _ (g1 φ a) x hx).1).mp (smul_le_mono (le_pointwise_from_family (h i).2 (group_action_preserves_subset (gamma_in_level3_implies_L_property (g1 φ a)) hx)) _)) r
    rwa [Finset.card_fin, ← mul_assoc _ (n : ℝ), ← mul_assoc _ n] at this
  · obtain ⟨φ, a, z⟩ := Finset.prod_eq_zero_iff.1 (eq_zero_of_pow_eq_zero z)
    obtain ⟨i, -, z⟩ := Finset.prod_eq_zero_iff.1 z
    exact ⟨_, g1 φ a, i, (div_eq_zero_iff.1 z).resolve_right (pow_ne_zero _ (vector_x cn (gamma_in_level3_implies_L_property (g1 φ a)) hx).1)⟩
  · obtain ⟨i, o⟩ := o _ (g1 φ a)
    exact hasDeriv_finset_prod_one_factor _ (fun i _ => analytic_implies_continuous_galois_analytic_approximation c (ms _ (g1 φ a) i).1 x hx) (Finset.mem_univ i) ((hasDeriv_mul (hasDeriv_linear_map _
      (fun y => group_action_preserves_subset (gamma_in_level3_implies_L_property (g1 φ a))) o) (hasDeriv_zero_of_continuous (((analytic_implies_continuous_galois_analytic_approximation c (evaluation_map_well_defined cn _).1 x hx).pow _).inv₀
        (pow_ne_zero _ (vector_x cn (gamma_in_level3_implies_L_property (g1 φ a)) hx).1)))).congr_left fun y => (div_eq_mul_inv _ _).symm)

theorem surj_onto_image (C : D.galois_descent_data_approximation_admissibility) {σ y y' u N} (p : 0 < N) (d : 3 ∣ N) (h : C.is_Galois_equivariant_pair σ y y' u) : ∀ x' ∈ D.X, ∃ x, C.transfer_relation_at_N σ u N x x' := by
  obtain ⟨u', -, a, b⟩ := (transfer_structure_congruence.zero_ring_subsingleton D (transfer_structure_congruence.transfer_from_class C) σ y y' u h).1
  exact fun x' q => ((C.lin N _ _ _ _ p d a).choose_spec.2 x' q).1.imp fun x e => (b N p x x').2 e

theorem to_mvpolynomial {j : ℕ} (A : Matrix κ κ ℂ) (σ : ℂ ≃+* ℂ) {P : MvPolynomial κ ℂ} (h : P.IsHomogeneous j) :
    ∃ P' : MvPolynomial κ ℂ, P'.IsHomogeneous j ∧ ∀ (z z' : κ → ℂ) (a : ℂ), A *ᵥ z' = a • (fun i => σ (z i)) →
      eval z' P' = a ^ j * σ (eval z P) := by
  refine ⟨aeval A.toMvPolynomial (map (σ : ℂ →+* ℂ) P), one_mul j ▸ (h.map _).aeval _ A.toMvPolynomial_isHomogeneous,
    fun z z' a b => ?_⟩
  have g : ∀ p : MvPolynomial κ ℂ, aeval z' p = eval z' p := fun _ => rfl
  rw [transfer_structure_congruence.polynomial_vanishing_transfer.eval_map_eq_ev, ← Z.OpSubgroupStructure.homogeneous_eval_scalar_mul (h.map _), ← b]
  exact (comp_aeval_apply _ (aeval z') _).trans (congrArg (fun y : κ → ℂ => eval y (map (σ : ℂ →+* ℂ) P))
    (funext fun i => (g _).trans (by rw [toMvPolynomial_eval_eq_apply])))

theorem det_continuity (cn : image_density_property) (matrix_entry_bound_conjTranspose : group_action_analytic_solution.domain_topology_conditions) : theta_scaling_existence_prop := by
  intro D C N k p d wt
  obtain ⟨c, -⟩ := matrix_entry_bound_conjTranspose D
  obtain ⟨r, height_zero_real, full⟩ := (C.base N p d).1.full
  have general_block_matrix := (C.base 3 three_pos dvd_rfl).1
  refine ⟨r, height_zero_real, fun σ y y' u κ B f power_p_minus_one_in_closure mk theta_specialization le => ?_⟩
  obtain ⟨A, -, hA⟩ := C.lin N σ y y' u p d mk
  have list_to_fin_function : ∀ i, D.symplectic_change_of_basis N (k * (r * κ)) fun x => C.θ 3 x i ^ (r * κ) := fun i =>
    Z.OpSubgroupStructure.power_of_bounded_function_q_submodule_and_formal_series ⟨general_block_matrix.jet_implies i, fun γ g => (componentwise_preserves_property wt i).2 γ (transfer_structure_congruence.set_antitone_in_M d g)⟩ _
  have T : ∀ f, D.symplectic_change_of_basis N (k * (r * κ)) f → ∃ f', D.symplectic_change_of_basis N (k * (r * κ)) f' ∧ ∀ x ∈ D.X, ∀ x' (a : ℂ),
      A *ᵥ C.θ N x' = a • (fun i => σ (C.θ N x i)) → f' x' = a ^ (k * κ) * σ (f x) := fun f q => by
    rw [mul_left_comm] at q ⊢
    obtain ⟨P, h, e⟩ := (full _ _).1 q
    obtain ⟨P', h', e'⟩ := to_mvpolynomial A σ h
    exact ⟨_, (full _ _).2 ⟨P', h', fun _ _ => rfl⟩, fun x hx x' a b => (e' _ _ a b).trans (by rw [e x hx])⟩
  obtain ⟨F, hF, lift_upper_half_plane⟩ := T f theta_specialization
  choose G hG gb_result using fun i => T _ (list_to_fin_function i)
  have key : ∀ x x', C.transfer_relation_at_N σ u N x x' → ∃ s : ℂ, s ≠ 0 ∧ C.θ 3 x' = s • σ ∘ C.θ 3 x ∧ (∃ i, G i x' ≠ 0) ∧ x ∈ D.X ∧
      ∀ i, s ^ (r * κ) * σ (f x) * G i x' = F x' * C.θ 3 x' i ^ (r * κ) := fun x x' ⟨v, a, b⟩ => by
    obtain ⟨hx, -, s, s0, e⟩ := (C.ex 3 σ three_pos dvd_rfl power_p_minus_one_in_closure).2 x x' v a (C.wf _ _ _ _ a).2.2.1
    obtain ⟨t, t0, e'⟩ := (hA x hx).2 x' v a b
    obtain ⟨i, n⟩ := Function.ne_iff.1 (general_block_matrix.model.ne x hx)
    refine ⟨s, s0, e, ⟨i, (gb_result i x hx x' t e').trans_ne (mul_ne_zero (pow_ne_zero _ t0)
      ((map_ne_zero σ).2 (pow_ne_zero _ n)))⟩, hx, fun i => ?_⟩
    rw [gb_result i x hx x' t e', lift_upper_half_plane x hx x' t e', e, Pi.smul_apply, smul_eq_mul, map_pow, mul_pow]
    ring
  choose! b hb using surj_onto_image C p d mk
  choose! s s0 s1 s2 cancellation_mod_three existence_bound_nat_param using fun x' q => key _ x' (hb x' q)
  refine ⟨fun x' => s x' ^ (r * κ) * σ (f (b x')), ⟨smooth_bounded_by general_block_matrix.jet_implies (smooth_local_division c (fun i => (Z.OpSubgroupStructure.bounded_fn_mul hF (list_to_fin_function i)).1.1)
    (fun i => (hG i).1.1) s2 existence_bound_nat_param) fun x q => (congrArg (Le B _ _) (s1 x q)).mpr (smul_le_mono (le_automorphism_invariant (le _ (cancellation_mod_three x q)) σ) _),
      fun γ g x q => ?_⟩, fun x x' h => ?_⟩
  · obtain ⟨i, n⟩ := s2 x q
    have := existence_bound_nat_param _ (group_action_preserves_subset (gamma_in_level3_implies_L_property g) q) i
    rw [(hG i).2 γ g x q, hF.2 γ g x q, show C.θ 3 (multiplicative_action_instance γ x) i ^ (r * κ) = _ from (list_to_fin_function i).2 γ g x q,
      mul_mul_mul_comm _ (F x), ← existence_bound_nat_param x q i] at this
    exact mul_right_cancel₀ (mul_ne_zero (pow_ne_zero _ (vector_x cn (gamma_in_level3_implies_L_property g) q).1) n) (this.trans (mul_mul_mul_comm _ _ _ _))
  · obtain ⟨t, t0, t1, ⟨i, n⟩, -, opaque_implication_3⟩ := key x x' h
    exact ⟨t, t0, t1, mul_right_cancel₀ n ((existence_bound_nat_param x' (C.wf _ _ _ _ h.choose_spec.1).2.1 i).trans (opaque_implication_3 i).symm)⟩

end almost_complex_lattice_automorphic.schwarz_vanishing_approximation.Q
