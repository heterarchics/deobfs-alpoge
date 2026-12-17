import Proofs.bounded_complexity
import Proofs.algebraic_transfer_localization
import Proofs.projection_eval_differentiability

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.evaluation_subspace.P
open Matrix Finset Complex Filter Topology almost_complex_lattice_automorphic.L
open galois_descent_framework (matrix_inverse_data)
open matrix_degree_bounded (le_pow_base_bound CoefficientData)
open arithmetic_galois_representation_data (algebraic_closure_Q_in_C structure_equiv_lift arithmetic_data_structure_arithmetic_galois_representation_data)
open fast_growing_bounds_algebraic.C.jacobian_nonvanishing_height_bounds (bounded_complexity_structure)
section
variable {B B' : Type} [CommRing B] [CommRing B'] {N n R j : ℕ} {P : subspace_data_structure B N n}
theorem propagation_of_structural_property {S : ℕ → B → Prop} (k : bounded_complexity_structure R S) (height_bound_implications : N ≤ R) (n1 : n ≤ R) (ok : P.base_change_data) (height_data_distance : ∀ i l a, j ≤ l → S l a → S (l + 3) (P.d i a))
    (cons_vector_def : ∀ u a, u.length ≤ 3 → ∀ q, S j (P.cons_vector u a q))
    (bs : ∀ b p q, (P.l b ᵥ* P.c p) q = ∑ i, (P.l i q * P.cons_vector [i] b p - P.l i p * P.cons_vector [i] b q))
    (h : ∀ i, ∃ w b, w.length ≤ 2 ∧ P.cons_vector w b = Pi.single i 1) : (∀ i p q, S j (P.Γ i p q)) ∧ ∀ p i q, S (j + 12) (P.c p i q) := by
  replace height_bound_implications := (Fintype.card_fin N).trans_le height_bound_implications
  have e : ∀ i u a, P.cons_vector (i :: u) a = P.d i ∘ P.cons_vector u a + P.cons_vector u a ᵥ* P.Γ i := fun _ _ _ => rfl
  have g : ∀ i p q, S j (P.Γ i p q) := fun i p q => by
    obtain ⟨w, b, l, s⟩ := h p
    simpa [e, s, Pi.single_apply, apply_ite (P.d i)] using cons_vector_def (i :: w) b (Nat.succ_le_succ l) q
  have x : ∀ a u p q, S (j + 4 * u.length + 4) ((P.cons_vector u a ᵥ* P.c p) q) := fun a u => by
    induction u with
    | nil => exact fun p q => (congrArg (S _) (bs a p q)).mpr (k.sum_preserves_S ((Fintype.card_fin n).trans_le n1) fun i =>
        k.sub_2 (k.mul (cons_vector_def [] i (by simp) q) (cons_vector_def _ _ (by simp) p)) (k.mul (cons_vector_def [] i (by simp) p) (cons_vector_def _ _ (by simp) q)))
    | cons i u ih =>
      intro p q
      have : (P.cons_vector (i :: u) a ᵥ* P.c p) q = P.d i ((P.cons_vector u a ᵥ* P.c p) q) + (∑ l, (P.cons_vector u a ᵥ* P.c p) l * P.Γ i l q +
          ∑ l, P.Γ i l p * (P.cons_vector u a ᵥ* P.c l) q) := by
        rw [e, add_vecMul, vecMul_vecMul, eq_add_of_sub_eq (ok.shift_deriv i p), vecMul_add, vecMul_add, ← vecMul_vecMul, ad_equivariance, vecMul_sum]
        simp only [vecMul_smul, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, transpose_apply, smul_eq_mul]
        simp only [vecMul, dotProduct, map_sum, Derivation.leibniz, smul_eq_mul, sum_add_distrib, map_apply, Function.comp_apply,
          mul_comm (P.c p _ q)]
        ring
      rw [this]
      exact k.add (height_data_distance i _ _ (by omega) (ih p q)) (k.add (k.dot_product height_bound_implications (ih p) fun l => k.le (g i l q)) (k.dot_product height_bound_implications (fun l => k.le (g i l p)) fun l => ih l q))
  refine ⟨g, fun p i q => ?_⟩
  obtain ⟨w, b, l, s⟩ := h i
  simpa [s] using k.le (x b w p q) (j := j + 12)
theorem lifting_structure_along_ring_hom (ok : P.base_change_data) (𝒬) {φ : B' →+* B} (inj : Function.Injective φ) (a : ∀ b, P.t b ∈ φ.range ∧ ∀ i, P.l b i ∈ φ.range ∧
    ∀ j, P.Γ b i j ∈ φ.range) (a' : ∀ i, P.h i ∈ φ.range ∧ ∀ j k, P.c i j k ∈ φ.range) (q : ∀ Q ∈ 𝒬, ∀ e, (P.τ Q).coeff e ∈ φ.range)
    (st : ∀ i a, P.d i (φ a) ∈ φ.range) (g : ∀ i, ∃ w b, P.cons_vector w b = Pi.single i 1) : ∃ P' : subspace_data_structure B' N n, P'.base_change_data ∧ P'.p_adic_field_data φ 𝒬 P := by
  choose t ht using fun i => (a i).1
  choose c hc using fun i j k => (a' i).2 j k
  choose h hh using fun i => (a' i).1
  choose Γ hΓ using fun i j k => ((a i).2 j).2 k
  choose l hl using fun i j => ((a i).2 j).1
  choose! τ hτ using fun Q (u : Q ∈ 𝒬) => (MvPolynomial.mem_range_map_iff_coeffs_subset (f := φ) (x := P.τ Q)).2 fun b p =>
    let ⟨e, _, v⟩ := MvPolynomial.mem_coeffs_iff.1 p; v ▸ q Q u e
  choose d hd using st
  let P' : subspace_data_structure B' N n := ⟨t, fun i => .mk' (AddMonoidHom.mk' (d i) fun a b => inj (by simp only [hd, map_add])).toIntLinearMap
    fun a b => inj (by simp [hd]), fun i => of (c i), h, fun i => of (Γ i), of l, τ⟩
  have up : P'.p_adic_field_data φ 𝒬 P := ⟨(funext hh).symm, (Matrix.ext hl).symm, fun i => (Matrix.ext (hc i)).symm,
    fun Q a => (hτ Q a).symm, fun i => ⟨(ht i).symm, (Matrix.ext (hΓ i)).symm, fun a => (hd i a).symm⟩⟩
  refine ⟨P', spanning_set_transfer_evaluation_lift_propagation up inj ok fun i => ?_, up⟩
  obtain ⟨w, b, s⟩ := g i
  exact Submodule.subset_span ⟨w, b, funext fun k => inj (Eq.trans (by simp [Pi.single_apply, apply_ite φ])
    (congrFun ((phi_commutes_with_perturbation up w b).trans s) k).symm)⟩
end
variable {D : data_bundle_almost_complex_lattice_automorphic} {K : matrix_inverse_data D} {μ : main_structure_frame_derivation_lift K} {T : structure_equiv_lift} {o : arithmetic_data_structure_arithmetic_galois_representation_data T D} {m : T.main_structure_graded_algebra_evaluation_complex} {ψ : T.F →+* μ.M} {x : T.X}
theorem existence_with_preserved_property (el : transfer_structure_congruence.algebraic_integer_fixed_vector) (twisted_coeval_term : zilber_pink_proof) (fs : smooth_implies_smooth_alt) (va : main_axiom_system) (pt : hodge_locus_property) (fr : realization_and_frame_condition) (hk : compatibility_transfer_condition_frame_derivation_lift) (span_of_algebra_map_image : frame_ring_homomorphism_structure μ o m ψ) {s : CoefficientData} {l : ℕ}
    {H : frobenius_lift_framework.graded_structure s.N l} {ν 𝒬 E₀} (sh : approx_condition_A s H ν 𝒬) (alternating_form : class_preserves_equivalence D s E₀) {a : extended_chart_data m s.m} {P : subspace_data_structure a.A s.N s.m} {c : derivation_basis_structure μ s.m} {𝓔}
    (dt : quaternion_structure o ψ a P c 𝓔) (eval_zero_iff : eigenvalue_scaling_condition_p_adic_valuation_galois_2 P.τ (ψ.comp a.A.subtype) 𝓔 𝒬 E₀) (exp_to_GL : T.ev x a.u ≠ 0)
    (W : ∀ a : extended_chart_data m s.m, subspace_data_structure a.A s.N s.m → Prop) (hW : W a P) :
    ∃ b : main_hypothesis_bundle_derivation_property_equivalence o m H 𝒬 E₀, quaternion_structure o ψ b.toextended_chart_data b.P c 𝓔 ∧ (b.E = fun y => 𝓔.map (μ.val y)) ∧ W b.toextended_chart_data b.P := by
  classical
  obtain ⟨amf_construction, ex, al⟩ := (pt T m s.m).1 a
  have ok := dt.ok
  have t_is_divisible_by_p := dt.t_is_divisible_by_p
  have f := fun x ε (h : a.shift_le_x x ε) => fr D s l H ν 𝒬 E₀ sh alternating_form K μ c a.A P _ 𝓔 _ ε ok dt.re (t_is_divisible_by_p x (nonvanishing_ev_implies_condition a h.1)) (eval_transfer_under_projection span_of_algebra_map_image h)
  have iso : ∀ x ε, a.shift_le_x x ε → ∃ g, matroid_isomorphism P 𝒬 ε g := fun x ε h =>
    let ⟨_, ⟨g, k, p, gi, e⟩, q⟩ := f x ε h; ⟨g, ((q g gi).2 eval_zero_iff).2 ⟨k, p, e⟩⟩
  have : CharZero μ.M := charZero_of_injective_algebraMap (algebraMap ℂ μ.M).injective
  have : CharZero a.A := (ψ.comp a.A.subtype).charZero
  refine ⟨⟨a, P, ⟨ok, dt.over_preserves_membership, fs s l H ν 𝒬 a.A P sh ok fun ε => ?_⟩, fun y => 𝓔.map (μ.val y), fun x ε h => ⟨iso x ε h,
    fun g gi => ((f x ε h).2.2 g gi).imp_right fun q => (q eval_zero_iff).1, fun γ p => ?_, fun component_x z hd => ?_⟩, fun x w u alpha_mul_w_zero w_is_grade_zero => ?_⟩,
    dt, rfl, hW⟩
  · obtain ⟨σ, x, h⟩ := al (fun z => exp_to_GL (by rw [z, map_zero])) ε
    obtain ⟨g, g1, g2⟩ := iso x _ h
    have e : σ.symm.toRingHom.comp (σ.toRingHom.comp ε) = ε := RingHom.ext fun _ => σ.symm_apply_apply _
    exact ⟨_, e ▸ map_transfer_residue_etale_existence_2 g1 σ.symm.toRingHom, fun Q q => by
      rw [RingHom.ext_int (Int.castRingHom ℂ) (σ.symm.toRingHom.comp (Int.castRingHom ℂ)), ← eval_matrix_map_commute, g2 Q q,
        MvPolynomial.map_map, e]⟩
  · obtain ⟨π, q, -⟩ := (va T).2.1 γ
    obtain ⟨e, e1, e2⟩ := transition_matrix_existence twisted_coeval_term va pt hk span_of_algebra_map_image dt dt γ π q
    obtain ⟨e₀, v, t⟩ := e2 x h.1 (u_in_specialization_set a γ p ▸ (T.evaluation_invariant_under_group_action_kth_power_subalgebra_galois_action γ a.u x).trans_ne h.1)
    rw [show π.comp a.A.subtype = a.A.subtype from RingHom.ext fun f => fixes_f_under_conj q p (h.2 f)] at e1
    have j : ∀ i b, a.d i (a.A.subtype (P.t b)) = if i = b then 1 else 0 := fun i b =>
      (congrArg _ (dt.over_preserves_membership b).1).trans ((a.ht b).2 i)
    have j' : (of fun b i => a.d i (a.A.subtype (P.t b))) = 1 := Matrix.ext fun b i =>
      (j i b).trans (by rw [one_apply]; exact if_congr eq_comm rfl rfl)
    obtain rfl := (twisted_coeval_term _ _ _ _ _ P P _ _ _ e 1 ok ok e1 (by rw [j', mul_one])).1 1 ⟨e1.ext, ⟨isUnit_one, fun x => by simp⟩, by simp,
      fun i => by
        rw [show (1 : sq_matrix s.N T.F).map (a.d i) = 0 from Matrix.ext fun p q => by simp [one_apply, apply_ite (a.d i)], zero_add,
          one_mul, mul_one, subspace_data_structure.derivation_image]
        simp only [j, ite_smul, one_smul, zero_smul, sum_ite_eq, mem_univ, if_true],
      by rw [j', Matrix.mul_one, Matrix.one_mul]⟩
    rw [t, show e₀ = 1 from Matrix.ext fun i j => ((span_of_algebra_map_image.val _ _ _).1 (v i j)).2.symm.trans ((congrArg (fun M => μ.val _ (M i j))
      (Matrix.map_one ψ (map_zero _) (map_one _))).trans (matrix_entrywise_approximation.one_2 (proj_mem_domain o x) i j).2), Matrix.one_mul]
  · obtain ⟨α, Q, a1, a2, -, a3⟩ := el D _ (proj_mem_domain o x) z hd
    obtain ⟨γ, rfl⟩ := (o.inj.2 α).2 (p_power_coprime_condition a1)
    have e := (o.eqv γ x).trans a2
    obtain ⟨π, q, -⟩ := (va T).2.1 γ
    obtain ⟨r, hr⟩ := (o.im.2 _ _).1 e.symm
    obtain ⟨_, -, e2⟩ := transition_matrix_existence twisted_coeval_term va pt hk span_of_algebra_map_image dt dt γ π q
    obtain ⟨e₀, v, t⟩ := e2 x h.1 (hr ▸ (a.hu.1 r x).trans_ne (mul_ne_zero (pow_ne_zero _ r.ne_zero) h.1))
    obtain ⟨g, gi, -⟩ := iso x ε h
    obtain ⟨rk, lm, -⟩ := ((f x ε h).2.2 g gi).1
    obtain ⟨Y, hY⟩ := full_rank_right_inverse_exists rk
    rw [e] at t
    beta_reduce
    generalize 𝓔.map (μ.val (o.pr x)) = V at t lm hY
    have nat_poly_bound_growth_bound_predicates : ∀ Q : Polynomial ℚ, V * le_pow_base_bound (Polynomial.aeval (o.mat γ) Q) = Polynomial.aeval e₀ Q * V := fun Q => by
      rw [show le_pow_base_bound _ = _ from (Polynomial.aeval_algHom_apply (Algebra.ofId ℚ ℂ).mapMatrix (o.mat γ) Q).symm]
      induction Q using Polynomial.induction_on with
      | C r => simp [Algebra.algebraMap_eq_smul_one]
      | add p q a b => rw [map_add, map_add, Matrix.mul_add, Matrix.add_mul, a, b]
      | monomial k r a =>
        rw [pow_succ, ← mul_assoc, map_mul, map_mul _ (_ * _), Polynomial.aeval_X, Polynomial.aeval_X, ← Matrix.mul_assoc, a,
          Matrix.mul_assoc, Matrix.mul_assoc]
        exact congrArg _ t
    refine commutant_commutation (sh.constant_direction_field.1 ▸ sh.constant_direction_field.2.1.transpose_relation) gi (fun f => component_x _ _ (val_monotone_subgroup (h.2 f))) (fun i j => component_x _ _ (v i j)) Q
      (gi.1.mul_left_cancel (lift_factorization_existence (E := V) (X := Y * g) (gi.1.mul_left_cancel (by
        rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hY, one_mul, mul_one])) ?_))
    rw [gi.2.1, mulVec_mulVec, Matrix.mul_assoc, ← lm, Matrix.mul_assoc, Matrix.mul_assoc, ← nat_poly_bound_growth_bound_predicates, ← a3]
    exact congrArg (fun M : sq_matrix D.n ℂ => g * (V * M)) (map_ad_map (Rat.castHom ℂ) z).symm
  · have iterated_power_tower_bounded_height_finiteness : Tendsto w (𝓝 0) (𝓝[D.X] o.pr x) := let ⟨d, e⟩ := differentiable_at_unit_ball K alpha_mul_w_zero (Metric.mem_ball_self one_pos)
      w_is_grade_zero ▸ ((galois_descent_framework.Ab.chart_tendsto_point K.tochart_data_structure (alpha_mul_w_zero.2.1 0 (Metric.mem_ball_self one_pos))).comp d.continuousAt).congr' (e.mono fun _ => Eq.symm)
    obtain ⟨r, hr⟩ := (o.im.2 _ _).1 (o.sc _ (proj_mem_domain o x)).1.symm
    have : Nonempty (a.A →+* ℂ) := (ex x u).nonempty
    choose! ε hε using ex
    have nb := (Metric.isOpen_ball.eventually_mem (Metric.mem_ball_self one_pos)).and (((continuous_on_section_eval K o a.hu.1 _
      (proj_mem_domain o x)).tendsto.comp iterated_power_tower_bounded_height_finiteness).eventually_ne (hr ▸ (a.hu.1 r x).trans_ne (mul_ne_zero (pow_ne_zero _ r.ne_zero) u)))
    refine ⟨fun z => ε (o.sec (w z)), nb.eventually_nhds.mono fun z p => ?_⟩
    obtain ⟨p1, p2⟩ := p.self_of_nhds
    have h := hε _ p2
    have e := (o.sc _ (alpha_mul_w_zero.2.1 z p1)).1
    have r := e ▸ t_is_divisible_by_p _ (nonvanishing_ev_implies_condition a p2)
    have v := e ▸ eval_transfer_under_projection span_of_algebra_map_image h
    have h_gamma_bound_9 := e ▸ (f _ _ h).1
    have q : ∀ b : a.A, (fun z => ε (o.sec (w z)) b) =ᶠ[𝓝 z] fun z => μ.val (w z) (ψ b) := fun b => p.mono fun z p =>
      (eval_transfer_under_projection span_of_algebra_map_image (hε _ p.2) b).2.symm.trans (congrArg (μ.val · _) (o.sc _ (alpha_mul_w_zero.2.1 z p.1)).1)
    have q' := fun j => (q (P.t j)).deriv_eq.trans (congrArg (fun t => deriv (fun z => μ.val (w z) t) z) (dt.re.co j).1)
    simp only [q']
    refine ⟨h, fun b => ((has_deriv_at_composed_evaluation alpha_mul_w_zero p1 r (v b).1).congr_of_eventuallyEq (q b)).congr_deriv (sum_congr rfl fun j _ => congrArg _
      ((congrArg _ ((dt.re.co j).2.1 b)).symm.trans (v _).2)), fun i k => (has_deriv_at_composed_evaluation alpha_mul_w_zero p1 r (h_gamma_bound_9 i k)).congr_deriv ?_⟩
    rw [Matrix.sum_mul, Matrix.sum_apply]
    refine sum_congr rfl fun j _ => ?_
    rw [Matrix.smul_mul]
    exact congrArg _ ((congrArg (fun M => μ.val _ (M i k)) (dt.re.co j).2.2.2).trans
      (matrix_entrywise_approximation.mul r.1 (fun _ _ => v _) (fun i k => ⟨h_gamma_bound_9 i k, rfl⟩) i k).2)

end almost_complex_lattice_automorphic.evaluation_subspace.P
