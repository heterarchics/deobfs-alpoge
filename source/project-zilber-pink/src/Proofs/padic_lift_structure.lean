import Proofs.adic_completion_expansion
import Proofs.frobenius_lift_solutions
import Proofs.adic_fixed_point_matrix

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.weight_decomposition_data
open Matrix Filter almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2 almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.filtration_structure_filtration_weight_decomposition
open frobenius_lift_framework (graded_structure)
variable {n l m m' m'' p : ℕ} {H : graded_structure n l} {μ : Fin l → ℤ} {Λ Λ' : algebraic_group_decomposition.lie_algebra_basis_structure l} {R R' R'' A A' : Type} [CommRing R] [CommRing R']
  [CommRing R''] [CommRing A] [CommRing A'] {a : matrix_inverse_data n m R} {b : matrix_inverse_data n m' R'} {I : Ideal A} {π : A} {x x' x'' : R →+* A}
  {Y Y' : sq_matrix n A} {u : Fin m → A}

variable (p H Λ a) in
structure padic_data_structure : Prop where
  pad : p_adic_complete_regular p R
  etale_and_subring : frame_structure_pade_approximation_main p a.t
  dt : ∀ i j, a.d i (a.t j) = if i = j then 1 else 0
  sub : ∀ i c, a.A i c ≠ 0 → H.wt c ∈ Λ
  valuation_implies : ∀ i j c, a.d i (a.A j c) - a.d j (a.A i c) = (ad H.L R (a.A i) *ᵥ a.A j) c
theorem lift_condition_for_members (h : a.base_change_data p H μ Λ) : padic_data_structure p H Λ a := ⟨h.pad.1, h.etale_and_subring, h.dt, h.sub, h.valuation_implies⟩
theorem ad_sum_linearity (c : Fin m → A) : ad H.L A (∑ j, c j • fun r => x (a.A j r)) = ∑ j, c j • (ad H.L R (a.A j)).map x := by
  simp only [L.ad_finset_sum, L.ad_smul_linear_bilinear_symplectic_bounds, ← map_ad_map]; rfl
theorem lift_ideal_map (f : A →+* A') {I' : Ideal A'} (l : I ≤ I'.comap f) (h : weight_decomposition_data H a I x x' Y) :
    weight_decomposition_data H a I' (f.comp x) (f.comp x') (Y.map f) := ⟨fun r => by simpa using l (h.1 r), h.2.elim fun q h =>
  ⟨f ∘ q, fun J => by simpa using congrArg f (h.1 J), fun k => (h.2 k).mono fun N t i j => by
    simpa [Matrix.sum_apply] using Ideal.le_comap_pow f k (Ideal.pow_right_mono l k (t i j))⟩⟩
theorem flat_mul_right {c : matrix_inverse_data n m'' R''} {d : jacobian_criterion_structure A} {y z} (h : derivation_compatibility_condition_p_adic_valuation_galois_2 H a b d x y Y) (k : derivation_compatibility_condition_p_adic_valuation_galois_2 H b c d y z Y') :
    derivation_compatibility_condition_p_adic_valuation_galois_2 H a c d x z (Y' * Y) := by
  rw [derivation_compatibility_condition_p_adic_valuation_galois_2, differential_matrix_data.derivation_matrix_product_levi, ← mul_assoc, ← k, add_mul, mul_assoc Y' _ Y, ← h, mul_add, add_assoc, mul_assoc]
theorem lift_ring_homomorphism_compat {φ : A →+* A} {ψ : R →+* R} (h : Lift p φ) (k : Lift p ψ) : cell_lifting_data (.span {(p : A)}) (x.comp ψ) (φ.comp x) :=
  fun f => by simpa using sub_mem (h (x f)) (Ideal.mem_span_singleton.2
    (by simpa using map_dvd x (Ideal.mem_span_singleton.1 (k f))) : x (ψ f) - x f ^ p ∈ _)
theorem span_t_le_R_one (f : A →+* A') : Ideal.span {(p : A)} ≤ (Ideal.span {(p : A')}).comap f :=
  (Ideal.span_singleton_le_iff_mem _).2 (by simp)
theorem prime_span_self_condition (hp : p.Prime) (o : p ≠ 2) (h : p_adic_complete_regular p A) : subspace_data_structure p (.span {(p : A)}) (p : A) := by
  have := h.2
  obtain ⟨q, hq⟩ := prime_span_is_prime hp (Ideal.mem_span_singleton_self (p : A)) o
  exact ⟨h.1, h.1, h.2, Ideal.mem_span_singleton_self _, Ideal.mem_span_singleton_self _, q, fun j => (hq j).1,
    fun j => Ideal.mem_span_singleton.2 ((dvd_pow_self _ (by omega)).trans (hq _).2), fun k =>
      (eventually_ge_atTop (2 * k)).mono fun j l => by
        rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]; exact (pow_dvd_pow _ (by omega)).trans (hq j).2⟩
def lie_ideal_is_full (hp : p.Prime) (h : subspace_data_structure p I π) : polynomial_function_family A :=
  have := h.2.2.1
  adic_tower_construction hp h.2.2.2.1 h.1 h.2.1 h.2.2.2.2.2.choose_spec.1 h.2.2.2.2.2.choose_spec.2.2
namespace padic_data_structure
variable (o : padic_data_structure p H Λ a)
include o
theorem error_bound_for_injective_evaluation [IsHausdorff I A] (project_onto_lie_g : (p : A) ∈ I) (δ : jacobian_criterion_structure A) (f : R) : δ (x f) = ∑ j, δ (x (a.t j)) * x (a.d j f) :=
  o.etale_and_subring.error_bound_for_injective_evaluation project_onto_lie_g (δ := δ.toLinearMap.toAddMonoidHom.comp x) (fun f g => (congrArg δ (map_mul x f g)).trans (δ.leibniz _ _)) o.dt f
def small_nats_distinct_mod_p_private : differential_matrix_data R (Fin n) m where
  d := a.d
  B i := ad H.L R (a.A i)
  mapped_G_satisfies_condition i j f := have := o.pad.2
    sub_eq_zero.1 ((o.error_bound_for_injective_evaluation (x := .id R) (Ideal.mem_span_singleton_self _) ⁅a.d i, a.d j⁆ f).trans (by
      simp [Derivation.commutator_apply, o.dt, apply_ite (a.d _)]))
  valuation_implies i j := by
    have e : ∀ i j, (ad H.L R (a.A j)).map (a.d i) = ad H.L R (a.d i ∘ a.A j) := fun i j => by
      ext; simp [ad_formula_weight_support_and_adic_conditions, mul_comm]
    rw [e, e, add_comm _ (ad H.L R (a.A i) * _), ← sub_eq_sub_iff_add_eq_add, ← L.ad_subtractive_simultaneous_diagonalization_lie, ← L.ad_antisymmetry_lie_algebra_adjoint_properties]
    exact congrArg _ (funext (o.valuation_implies i j))
theorem coincidence : ∀ w, filtration_structure_module_map_teichmuller_2.cons_vector H a w = o.small_nats_distinct_mod_p_private.cons_vector w
  | [] => rfl
  | i :: w => by rw [filtration_structure_module_map_teichmuller_2.cons_vector, coincidence w]; rfl
theorem flat_map_eq [IsHausdorff I A] (project_onto_lie_g : (p : A) ∈ I) {η : R' →+* R} {Γ : sq_matrix n R}
    (h : ∀ i, derivation_compatibility_condition_p_adic_valuation_galois_2 H a b (a.d i) (.id R) η Γ) (d : jacobian_criterion_structure A) : derivation_compatibility_condition_p_adic_valuation_galois_2 H a b d x (x.comp η) (Γ.map x) := by
  simp only [derivation_compatibility_condition_p_adic_valuation_galois_2, ad_sum_linearity, RingHom.id_apply, o.dt, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ,
    if_true, RingHom.coe_id, Matrix.map_id] at h ⊢
  rw [show (Γ.map x).map d = ∑ j, d (x (a.t j)) • (Γ.map (a.d j)).map x by
    ext i j; simpa [Matrix.sum_apply] using o.error_bound_for_injective_evaluation project_onto_lie_g d _, Finset.mul_sum, ← Finset.sum_add_distrib]
  simp only [mul_smul_comm, ← smul_add, ← Matrix.map_mul, ← Matrix.map_add _ (map_add x), h, RingHom.comp_apply,
    o.error_bound_for_injective_evaluation project_onto_lie_g d (η _), Finset.sum_smul]
  rw [Finset.sum_comm, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.map_mul, ← smul_mul_assoc]
  congr 1; ext i j; simp [Matrix.sum_apply, Finset.mul_sum, mul_assoc]
theorem gamma_in_level3_implies_L_property (F : polynomial_function_family A) : weight_condition_and_lattice_diff H Λ (o.small_nats_distinct_mod_p_private.Y F x u) := by
  have j : ∀ w, multiplicative_submultiplicative H Λ (o.small_nats_distinct_mod_p_private.cons_vector w) := fun w => by
    induction w with
    | nil => exact one_weight_support_and_adic_conditions.2
    | cons i w ih => exact multiplicative_submultiplicative.add (fun r s e => ih r s fun z => e ((congrArg (a.d i) z).trans (map_zero _)))
                      (ih.mul (vector_weight_support.ad (o.sub i)) fun _ s _ t => add_mem s t)
  have s : ∀ (B : Type) [CommRing B] (M : sq_matrix n B) k, ∑ l, M l k • matrix_int_cast (H.L.c l) = ad H.L B (M *ᵥ Pi.single k 1) :=
    fun B _ M k => by simp [ad]
  refine ⟨⟨(isUnit_iff_isUnit_det _).2 (isUnit_det_of_left_inverse ((o.small_nats_distinct_mod_p_private.cocycle_property o.dt (-u)).2.symm.trans
    (by rw [add_neg_cancel, differential_matrix_data.transition_matrix_zero_u]))), fun v => ?_⟩, fun r c e =>
    by_contra fun z => e ((o.small_nats_distinct_mod_p_private.Y_apply F x u r c).trans ((congrArg (F.S u) (funext fun J => (congrArg x
      (by_contra fun t => z (j _ r c t))).trans (map_zero x))).trans (map_zero _)))⟩
  have := o.small_nats_distinct_mod_p_private.commutation_y_f_x_u_with_c F x u H.L.c fun i k => by
    rw [s, ← show ad H.L R (Pi.single k 1) = matrix_int_cast (H.L.c k) by simp [ad, Pi.single_apply]]; exact (L.ad_antisymmetry_lie_algebra_adjoint_properties _ _).symm
  simp only [s] at this
  conv_rhs => rw [pi_eq_sum_univ' v, mulVec_sum, L.ad_finset_sum, Finset.sum_mul]
  simp only [mulVec_smul, L.ad_smul_linear_bilinear_symplectic_bounds, smul_mul_assoc, ← this]
  simp only [ad, Finset.mul_sum, mul_smul_comm]
variable (hp : p.Prime) (h : subspace_data_structure p I π)
include hp h
theorem mem_open_map_mul (product_height : cell_lifting_data I x x') (hu : ∀ i, x' (a.t i) = x (a.t i) + π * u i) :
    o.small_nats_distinct_mod_p_private.transfer_relation_c (lie_ideal_is_full hp h) x u = x' ∧ ∀ Y, weight_decomposition_data H a I x x' Y ↔ Y = o.small_nats_distinct_mod_p_private.Y (lie_ideal_is_full hp h) x u := by
  have := h.2.2.1
  have q : ∀ J, (∏ i, (J i).factorial) • ((lie_ideal_is_full hp h).co J * polynomial_function_family.monomial_to_poly u J) = ∏ i, (x' (a.t i) - x (a.t i)) ^ J i := fun J => by
    rw [← smul_mul_assoc, polynomial_function_family.co_intertwining, ← Finset.prod_pow_eq_pow_sum, polynomial_function_family.monomial_to_poly, ← Finset.prod_mul_distrib]
    simp only [hu, add_sub_cancel_left, mul_pow]; rfl
  have t : ∀ k, ∀ᶠ N in atTop, algebraic_group_decomposition.comparison_condition (I ^ k) (o.small_nats_distinct_mod_p_private.Y (lie_ideal_is_full hp h) x u) (∑ J ∈ Fintype.piFinset fun _ => Finset.range N,
      ((lie_ideal_is_full hp h).co J * polynomial_function_family.monomial_to_poly u J) • (filtration_structure_module_map_teichmuller_2.cons_vector H a (product_eval J)).map x) := fun k => eventually_all.2 fun i => eventually_all.2 fun j =>
    ((tendsto_atTop_finset_of_monotone (fun _ _ l => Fintype.piFinset_subset _ _ fun _ => Finset.range_mono l) fun J =>
      ⟨∑ i, J i + 1, Fintype.mem_piFinset.2 fun i => Finset.mem_range_succ_iff.2
        (Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_univ i))⟩).eventually
      ((lie_ideal_is_full hp h).bounded_sum_inductive u (fun J => x (o.small_nats_distinct_mod_p_private.cons_vector (product_eval J) i j)) k)).mono fun N e => by
        simpa only [Matrix.sub_apply, Matrix.sum_apply, Matrix.smul_apply, map_apply, differential_matrix_data.Y_apply, o.coincidence, smul_eq_mul,
          mul_assoc] using! e
  refine ⟨o.etale_and_subring.ext h.2.2.2.1 (fun f => by
    simpa using sub_mem (I.mem_of_dvd ((o.small_nats_distinct_mod_p_private.pi_divides_Y_and (lie_ideal_is_full hp h) x u).1 f) h.2.2.2.2.1) (product_height f))
    fun i => (o.small_nats_distinct_mod_p_private.dual_basis_action _ x u o.dt i).trans (hu i).symm, fun Y => ⟨fun ⟨_, q', e, s⟩ => ?_, fun e => e ▸ ⟨product_height, _, q, t⟩⟩⟩
  obtain rfl : q' = _ := funext fun J => (lie_ideal_is_full hp h).eq_of_forall_mul_equiv (Finset.prod_ne_zero_iff.2 fun i _ => (J i).factorial_ne_zero)
    ((e J).trans (q J).symm)
  exact Matrix.ext fun i j => sub_eq_zero.1 (eq_zero_of_mem_all_powers (I := I) fun k => ((s k).and (t k)).exists.elim fun N c =>
    (congrArg (· ∈ I ^ k) (sub_sub_sub_cancel_right _ _ _)).mp (sub_mem (c.1 i j) (c.2 i j)))
theorem strict_fderiv_matrix_exp (product_height : cell_lifting_data (.span {π}) x x') : ∃ u, (∀ i, x' (a.t i) = x (a.t i) + π * u i) ∧
    o.small_nats_distinct_mod_p_private.transfer_relation_c (lie_ideal_is_full hp h) x u = x' ∧ ∀ Y, weight_decomposition_data H a I x x' Y ↔ Y = o.small_nats_distinct_mod_p_private.Y (lie_ideal_is_full hp h) x u := by
  choose u hu using fun i => Ideal.mem_span_singleton.1 (product_height (a.t i))
  exact ⟨u, fun i => eq_add_of_sub_eq' (hu i), o.mem_open_map_mul hp h (fun f => (Ideal.span_singleton_le_iff_mem _).2 h.2.2.2.2.1 (product_height f))
    fun i => eq_add_of_sub_eq' (hu i)⟩
variable (product_height : cell_lifting_data (.span {π}) x x')
include product_height
theorem unique_transition_matrix : ∃! Y, weight_decomposition_data H a I x x' Y := (o.strict_fderiv_matrix_exp hp h product_height).elim fun _ k => ⟨_, (k.2.2 _).2 rfl, fun _ => (k.2.2 _).1⟩
variable (t : weight_decomposition_data H a I x x' Y)
include t
theorem implies_conditions : weight_condition_and_lattice_diff H Λ Y ∧ ∀ i j, π ∣ (Y - 1) i j := (o.strict_fderiv_matrix_exp hp h product_height).elim fun u k => (k.2.2 _).1 t ▸
  ⟨o.gamma_in_level3_implies_L_property _, (o.small_nats_distinct_mod_p_private.pi_divides_Y_and (lie_ideal_is_full hp h) x u).2⟩
theorem transition_matrix_transitivity (md' : cell_lifting_data (.span {π}) x' x'') (t' : weight_decomposition_data H a I x' x'' Y') : weight_decomposition_data H a I x x'' (Y' * Y) := by
  obtain ⟨u, a1, rfl, a2⟩ := o.strict_fderiv_matrix_exp hp h product_height
  obtain ⟨v, bound_iterated, -, k_leq_R_bound⟩ := o.strict_fderiv_matrix_exp hp h md'
  refine ((o.mem_open_map_mul hp h (u := u + v) (fun f => by simpa using add_mem (t'.1 f) (t.1 f)) fun i => ?_).2 _).2 ?_
  · rw [bound_iterated, a1, Pi.add_apply, mul_add, add_assoc]
  · rw [(a2 _).1 t, (k_leq_R_bound _).1 t', (o.small_nats_distinct_mod_p_private.cocycle_property o.dt v).2]
theorem transition_matrix_ring_homomorphism_compat (o' : padic_data_structure p H Λ' b) {η : R' →+* R} {Γ : sq_matrix n R} (fl : ∀ i, derivation_compatibility_condition_p_adic_valuation_galois_2 H a b (a.d i) (.id R) η Γ)
    (t' : weight_decomposition_data H b I (x.comp η) (x'.comp η) Y') : Y' * Γ.map x = Γ.map x' * Y := by
  obtain ⟨v, bound_iterated, -, k_leq_R_bound⟩ := o'.strict_fderiv_matrix_exp hp h (x := x.comp η) (x' := x'.comp η) fun f => product_height (η f)
  obtain ⟨u, -, rfl, a2⟩ := o.strict_fderiv_matrix_exp hp h product_height
  have := o.pad.2
  rw [(a2 _).1 t, (k_leq_R_bound _).1 t']
  exact (o.small_nats_distinct_mod_p_private.lift_compat_map_eq o'.small_nats_distinct_mod_p_private η (fun k => η (b.t k)) (fun i => o'.error_bound_for_injective_evaluation (Ideal.mem_span_singleton_self _) (a.d i))
    (fun i => by simpa [derivation_compatibility_condition_p_adic_valuation_galois_2, ad_sum_linearity, o.dt] using! fl i) bound_iterated).2
theorem derivation_transition_matrix {d : jacobian_criterion_structure A} (c : d π = 0) (l : ∀ k, ∀ z ∈ I ^ k, d z ∈ I ^ k) : derivation_compatibility_condition_p_adic_valuation_galois_2 H a a d x x' Y := by
  obtain ⟨u, a1, rfl, a2⟩ := o.strict_fderiv_matrix_exp hp h product_height
  have := h.2.2.1
  rw [derivation_compatibility_condition_p_adic_valuation_galois_2, (a2 _).1 t, (o.small_nats_distinct_mod_p_private.derivation_expansion_formula_commuting_derivation_matrices ⟨c, l⟩ (o.error_bound_for_injective_evaluation h.2.2.2.1 d)).2, ad_sum_linearity, ad_sum_linearity]
  simp only [a1, map_add, d.leibniz, c, smul_zero, add_zero]
  exact sub_add_cancel _ _
theorem transition_matrix_expansion_formula {𝔟 : Ideal A} {k : ℕ} (l : I ^ k ≤ 𝔟) (hu : ∀ i, x' (a.t i) = x (a.t i) + π * u i)
    (s : ∀ i j, ∀ r ∈ I, r * (u i * u j) ∈ 𝔟) : (∀ f, ∃ e ∈ 𝔟, x' f = x f + π * (∑ j, u j * x (a.d j f) + e)) ∧
      ∃ e : sq_matrix n A, (∀ i j, e i j ∈ 𝔟) ∧ Y = 1 + π • (ad H.L A (∑ j, u j • fun r => x (a.A j r)) + e) := by
  obtain ⟨rfl, a2⟩ := o.mem_open_map_mul hp h t.1 hu
  rw [(a2 _).1 t, ad_sum_linearity]
  exact o.small_nats_distinct_mod_p_private.ideal_expansion_pair (lie_ideal_is_full hp h) x u l fun i j K r e =>
    s i j r ((lie_ideal_is_full hp h).coefficient_divisibility_derivation_leibniz_expansion h.2.2.2.2.1 h.2.2.2.2.2.choose_spec.2.1 i j K r e)
end padic_data_structure
theorem derivation_preserves_span_powers (d : jacobian_criterion_structure A) (k : ℕ) : ∀ z ∈ Ideal.span {(p : A)} ^ k, d z ∈ Ideal.span {(p : A)} ^ k := by
  simp only [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
  rintro _ ⟨z, rfl⟩
  exact ⟨d z, by rw [← Nat.cast_pow, ← nsmul_eq_mul, map_nsmul, nsmul_eq_mul]⟩
theorem low (h : ∀ i j, π ∣ (Y - 1) i j) (i j : Fin n) (l : H.wt i ⬝ᵥ μ < H.wt j ⬝ᵥ μ) : π ∣ Y i j := by
  simpa [one_apply_ne (ne_of_apply_ne (H.wt · ⬝ᵥ μ) l.ne)] using h i j

theorem transfer_relation_c : existence_uniqueness_of_solutions := fun _ _ H s => (lift_preserves_property_probabilistic_independence_bounds s).imp fun c g => ⟨g.1, fun Λ p μ hp l w m R _ a ok A _ I π x x' h product_height => by
  have o := lift_condition_for_members ok
  refine ⟨o.unique_transition_matrix hp h product_height, fun Y t => ?_⟩
  obtain ⟨bound_iterated, k_leq_R_bound⟩ := o.implies_conditions hp h product_height t
  have := h.2.2.1
  exact ⟨bound_iterated, fun i j => Ideal.mem_span_singleton.2 (k_leq_R_bound i j), fun e => ((g.2 p μ hp l w).2 A I this h.2.2.2.1).regular_p_divisibility_factorization h.1
    (IsAdicComplete.le_jacobson_bot I h.2.2.2.1) bound_iterated (low (e ▸ k_leq_R_bound)), fun _ _ => o.transition_matrix_transitivity hp h product_height t⟩⟩
theorem lift_compat_map_eq : intertwiner_compatibility := fun _ _ _ _ => ⟨1, one_pos, fun _ _ _ hp _ _ _ _ _ _ ok _ _ _ _ _ _ _ _ _ h_out_component fl _ _ _ _ _ _ h product_height t =>
  (lift_condition_for_members ok).transition_matrix_ring_homomorphism_compat hp h product_height t (lift_condition_for_members h_out_component) fl⟩
theorem derivative_transition_matrix (h : a.base_change_data p H μ Λ) (i : Fin m) : derivation_compatibility_condition_p_adic_valuation_galois_2 H a a (a.d i) (.id R) a.φ a.G := by
  simpa [derivation_compatibility_condition_p_adic_valuation_galois_2, h.dt] using h.flat i
theorem special_theta_set : frobenius_lift_theta_axioms_bundle := fun _ _ H s => (lift_preserves_property_probabilistic_independence_bounds s).imp fun c g => ⟨g.1, fun Λ p μ hp l w m R _ a ok A _ φ x pa p_lifts_to_ring => by
  have o := lift_condition_for_members ok
  have h := prime_span_self_condition hp (by have := (g.2 p μ hp l w).1; omega) pa
  have product_height := fun x : R →+* A => lift_ring_homomorphism_compat (x := x) p_lifts_to_ring ok.pad.2
  have := pa.2
  obtain ⟨Y, t, un⟩ := o.unique_transition_matrix hp h (product_height x)
  refine ⟨⟨_, ⟨Y, t, rfl⟩, fun _ ⟨Y', t', e⟩ => un Y' t' ▸ e⟩, ?_⟩
  rintro _ ⟨Y, t, rfl⟩
  obtain ⟨bound_iterated, k_leq_R_bound⟩ := o.implies_conditions hp h (product_height x) t
  obtain ⟨Y', c1, c2⟩ := ((g.2 p μ hp l w).2 A _ this h.2.2.2.1).regular_p_divisibility_factorization h.1 (IsAdicComplete.le_jacobson_bot _ h.2.2.2.1) bound_iterated (low k_leq_R_bound)
  obtain ⟨k, matrix_right_inverse, matrix_left_inverse⟩ := ok.wn
  refine ⟨⟨_, bounded_mul_F c1 (map_weight_support_and_adic_conditions_3 matrix_right_inverse x), by rw [matrix_left_inverse, Matrix.map_mul, map_weight_support_and_adic_conditions_4, ← mul_assoc, c2, mul_assoc]⟩, fun d => flat_mul_right
    (o.flat_map_eq h.2.2.2.1 (derivative_transition_matrix ok) d) (o.derivation_transition_matrix hp h (product_height x) t (d.map_natCast p) (derivation_preserves_span_powers d)), ?_⟩
  rintro x' _ Z ⟨Y₁, t₁, rfl⟩ z
  have double_poly_map : cell_lifting_data _ (x.comp a.φ) (x'.comp a.φ) := fun f => z.1 (a.φ f)
  obtain ⟨Y₂, t₂, -⟩ := o.unique_transition_matrix hp h double_poly_map
  have z' := lift_ideal_map φ (span_t_le_R_one φ) z
  have t₃ := o.transition_matrix_transitivity hp h double_poly_map t₂ (product_height x') t₁
  rw [commutes_with_all_tovs, mul_assoc, ← o.transition_matrix_ring_homomorphism_compat hp h z.1 z o (derivative_transition_matrix ok) t₂, ← mul_assoc, ← mul_assoc,
    (o.unique_transition_matrix hp h t₃.1).unique t₃ (o.transition_matrix_transitivity hp h (product_height x) t z'.1 z')]⟩
theorem padic_data_structure.action_identity_compat (o : padic_data_structure p H Λ a) (hp : p.Prime) (h : subspace_data_structure p I π) (G : hypothesis_structure_nonzero_weights H μ A) (e : Fin m ≃ {c // H.wt c ⬝ᵥ μ = -1 ∧ H.wt c ∈ Λ})
    (he : IsUnit (of fun i j => a.A i (e j).1).det) (x : R →+* A) (Z : vec_2 n A) (lo : main_arithmetic_geometry_results H μ Λ Z) :
    ∃! x', cell_lifting_data (Ideal.span {π}) x x' ∧ ∃ Y, weight_decomposition_data H a I x x' Y ∧ strict_weight_vanishing H μ (Y * ex H (π • Z)) := by
  have := h.2.2.1
  have j := IsAdicComplete.le_jacobson_bot I
  have dvd_implies_mem : ∀ {r}, π ∣ r → r ∈ I := fun t => I.mem_of_dvd t h.2.2.2.2.1
  have mv : ∀ (J : Ideal A) (M : sq_matrix n A) v i, (∀ r, M i r * v r ∈ J) → (M *ᵥ v) i ∈ J := fun J M v i t => by
    rw [mulVec, dotProduct]; exact sum_mem fun r _ => t r
  have scalar_mul_preserves_valuation : main_arithmetic_geometry_results H μ Λ (π • Z) := fun i t => lo i (right_ne_zero_of_mul t)
  have h0 : ∀ i, G.h (e i).1 = 0 := fun i => by_contra fun t => by simpa [show H.wt _ = 0 from G.h_satisfies_weight_zero _ t] using (e i).2.1
  have product_height : ∀ x u, cell_lifting_data (.span {π}) x (o.small_nats_distinct_mod_p_private.transfer_relation_c (lie_ideal_is_full hp h) x u) := fun x u f =>
    Ideal.mem_span_singleton.2 ((o.small_nats_distinct_mod_p_private.pi_divides_Y_and (lie_ideal_is_full hp h) x u).1 f)
  have k := fun x u => ((o.mem_open_map_mul hp h (fun f => dvd_implies_mem (Ideal.mem_span_singleton.1 (product_height x u f))) (o.small_nats_distinct_mod_p_private.dual_basis_action _ x u o.dt)).2 _).2 rfl
  have d : ∀ u i, π ∣ (o.small_nats_distinct_mod_p_private.Y (lie_ideal_is_full hp h) x u *ᵥ (G.h + π • Z) - G.h) i := fun u i => by
    rw [show o.small_nats_distinct_mod_p_private.Y (lie_ideal_is_full hp h) x u *ᵥ (G.h + π • Z) - G.h = (o.small_nats_distinct_mod_p_private.Y (lie_ideal_is_full hp h) x u - 1) *ᵥ (G.h + π • Z) + π • Z by
      rw [sub_mulVec, one_mulVec]; abel]
    refine dvd_add ?_ ⟨Z i, rfl⟩
    rw [mulVec, dotProduct]
    refine Finset.dvd_sum fun r _ => Dvd.dvd.mul_right ?_ _
    exact (o.small_nats_distinct_mod_p_private.pi_divides_Y_and (lie_ideal_is_full hp h) x u).2 i r
  choose F hF using fun u i => d u (e i).1
  simp only [Pi.sub_apply, h0, sub_zero] at hF
  have q : ∀ u, strict_weight_vanishing H μ (o.small_nats_distinct_mod_p_private.Y (lie_ideal_is_full hp h) x u * ex H (π • Z)) ↔ F u = 0 := fun u => by
    have b := bounded_mul_F (o.gamma_in_level3_implies_L_property (x := x) (u := u) (lie_ideal_is_full hp h)) (G.ex_mul_vec_eq_id scalar_mul_preserves_valuation)
    have v := fun i => (congrFun ((mulVec_mulVec _ _ _).symm.trans (congrArg _ (G.ex_mul_vec_add_shift scalar_mul_preserves_valuation))) _).trans (hF u i)
    refine ⟨fun t => funext fun i => h.2.1.1 ((v i).symm.trans ?_), fun t => G.fixed_point_iff_commute_lift b (G.unit_mod_jacobson_lifts j ?_) (funext fun i => ?_)⟩
    · simpa only [matrix_mv_polynomial_entries, mulVec_diagonal, (e i).2.1, if_true, one_mul, Pi.zero_apply, mul_zero] using congrFun (G.pred_implies_annihilates_fGh t) (e i).1
    · rw [Matrix.map_mul, G.ex_base_change, show Ideal.Quotient.mk I ∘ (π • Z) = 0 from funext fun i =>
        Ideal.Quotient.eq_zero_iff_mem.2 (dvd_implies_mem ⟨_, rfl⟩), show (o.small_nats_distinct_mod_p_private.Y (lie_ideal_is_full hp h) x u).map (Ideal.Quotient.mk I) =
          (1 : sq_matrix _ A).map (Ideal.Quotient.mk I) from Matrix.ext fun r c => Ideal.Quotient.eq.2
            (dvd_implies_mem ((o.small_nats_distinct_mod_p_private.pi_divides_Y_and (lie_ideal_is_full hp h) x u).2 r c))]
      simp [ex, L.ad_zero_simultaneous_diagonalization_lie, prod_X_sub_C, matroid_structure_entropy_decomposition_determinant_4]
    · rw [matrix_mv_polynomial_entries, mulVec_diagonal, Pi.zero_apply]
      split_ifs with c
      · refine mul_eq_zero_of_right _ (by_contra fun z => z ?_)
        obtain ⟨r, rfl⟩ : ∃ r, (e r).1 = i := ⟨e.symm ⟨i, c, multiplicative_submultiplicative.map_submodule_by_linear (U := Λ) b.2 G.h_satisfies_weight_zero (fun _ s _ t => by
          rwa [Set.mem_singleton_iff.1 t, add_zero]) i z⟩, by simp⟩
        rw [v, t, Pi.zero_apply, mul_zero]
      · exact zero_mul _
  obtain ⟨u, u1, double_submodule_via_product⟩ := hensel_unique_root (I := I) F (L := ((of fun i j => a.A i (e j).1).map x)ᵀ)
    (by rw [det_transpose, ← RingHom.mapMatrix_apply, ← RingHom.map_det]; exact he.map x) fun N u z t i => by
      obtain ⟨-, E, e1, e2⟩ := o.transition_matrix_expansion_formula hp h (product_height _ z) (k (o.small_nats_distinct_mod_p_private.transfer_relation_c (lie_ideal_is_full hp h) x u) z) (𝔟 := I ^ (N + 1)) le_rfl
        (o.small_nats_distinct_mod_p_private.dual_basis_action _ _ z o.dt) fun i j r s => by
          rw [pow_succ']; exact Ideal.mul_mem_mul s (Ideal.mul_mem_right _ _ (t i))
      have := hF (u + z) i
      rw [(o.small_nats_distinct_mod_p_private.cocycle_property o.dt z).2, ← mulVec_mulVec, e2, add_mulVec, one_mulVec, smul_mulVec, Pi.add_apply, hF, Pi.smul_apply,
        smul_eq_mul, ← mul_add] at this
      rw [Pi.sub_apply, Pi.sub_apply, ← h.2.1.1 this, add_sub_cancel_left, add_mulVec, Pi.add_apply, add_sub_right_comm,
        ad_sum_linearity, sum_mulVec, Finset.sum_apply, show (((of fun i j => a.A i (e j).1).map x)ᵀ *ᵥ z) i = ∑ r, x (a.A r (e i).1) * z r from rfl,
        ← Finset.sum_sub_distrib]
      refine add_mem (sum_mem fun r _ => ?_) (mv _ _ _ _ fun r => Ideal.mul_mem_right _ _ (e1 _ r))
      rw [smul_mulVec, Pi.smul_apply, smul_eq_mul, mul_comm _ (z r), ← mul_sub, pow_succ]
      refine Ideal.mul_mem_mul (t r) ?_
      rw [← map_ad_map, eq_add_of_sub_eq (rfl : o.small_nats_distinct_mod_p_private.Y (lie_ideal_is_full hp h) x u *ᵥ (G.h + π • Z) - G.h = _), mulVec_add, L.ad_antisymmetric_simultaneous_diagonalization_lie _ G.h,
        G.ad_h_maps_to_mu, weight_diagonal_matrix, Pi.add_apply, Pi.neg_apply, mulVec_diagonal, (e i).2.1, add_sub_assoc]
      exact add_mem (mv _ _ _ _ fun s => I.mul_mem_left _ (dvd_implies_mem (d u s)))
        (by simpa using dvd_implies_mem (Ideal.mem_span_singleton.1 (product_height x u (a.A r (e i).1))))
  refine ⟨_, ⟨product_height x u, _, k x u, (q u).2 u1⟩, fun x' ⟨bound_iterated, Y, k_leq_R_bound, card_le_two_pow_T⟩ => ?_⟩
  obtain ⟨v, -, rfl, block_matrix_assembly⟩ := o.strict_fderiv_matrix_exp hp h bound_iterated
  rw [double_submodule_via_product v ((q v).1 ((block_matrix_assembly _).1 k_leq_R_bound ▸ card_le_two_pow_T))]
theorem gl_int_to_matrix_R : parametric_solver_property := fun _ _ H s => (lift_preserves_property_probabilistic_independence_bounds s).imp fun c g => ⟨g.1, fun Λ p μ hp l w m R _ a ok A _ I π x h =>
  have := h.2.2.1
  have G := (g.2 p μ hp l w).2 A I this h.2.2.2.1
  ⟨ok.global_lift_condition.elim fun e he => (lift_condition_for_members ok).action_identity_compat hp h G e he x, fun _ => G.unique_Z_mod_pi_exists h.2.1 (IsAdicComplete.le_jacobson_bot I h.2.2.2.2.1)⟩⟩

end almost_complex_lattice_automorphic.weight_decomposition_data
