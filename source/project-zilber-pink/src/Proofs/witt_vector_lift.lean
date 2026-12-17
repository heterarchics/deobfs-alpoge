import Proofs.weight_gap_divisibility

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.pade_approximation_main.matrix_determinant_diophantine_approximation
open Matrix filtration_structure_module_map_teichmuller_2 filtration_structure_module_map_teichmuller_2.filtration_structure_filtration_weight_decomposition
open almost_complex_lattice_automorphic.weight_decomposition_data (padic_data_structure lift_condition_for_members lift_ideal_map flat_mul_right lift_ring_homomorphism_compat span_t_le_R_one prime_span_self_condition derivative_transition_matrix frame_structure_pade_approximation_main eq_zero_of_mem_all_powers)
open frobenius_lift_framework (graded_structure)
open Ideal (span mem_span_singleton mem_span_singleton_self)
variable {n l m m' p N k : ℕ} {H : graded_structure n l} {μ : Fin l → ℤ} {Λ Λ' : algebraic_group_decomposition.lie_algebra_basis_structure l} {R R' A B W : Type} [CommRing R] [CommRing R']
  [CommRing A] [CommRing B] [CommRing W] {a : matrix_inverse_data n m R} {b : matrix_inverse_data n m' R'} {x x' : R →+* A} {φ : A →+* A} {g g' G G' Y Γ : sq_matrix n A}
  {Z Z' : vec_2 n A}

variable {U V : presentation_data_pade_approximation_main p W m} {σ : W →+* W}
local notation "mk" => Ideal.Quotient.mk
theorem adic_complete_unique_lift_witt_vector_factorization (el : formal_etale_algebraic_uniqueness) (hp : p.Prime) (U : presentation_data_pade_approximation_main p W m) {I : Ideal B} (c : IsAdicComplete I B) (u : (p : B) ∈ I) (w : W →+* B)
    (τ : Fin m → B) (y : U.S →+* B ⧸ I) (h1 : ∀ a, y (U.j a) = mk I (w a)) (h2 : ∀ i, y (U.t i) = mk I (τ i)) :
    ∃! y' : U.S →+* B, (∀ f, mk I (y' f) = y f) ∧ y'.comp U.j = w ∧ ∀ i, y' (U.t i) = τ i :=
  (existsUnique_congr fun _ => and_congr RingHom.ext_iff ⟨fun e => ⟨RingHom.ext fun a => by simpa using RingHom.congr_fun e (.C a),
    fun i => by simpa using RingHom.congr_fun e (.X i)⟩, fun e => MvPolynomial.ringHom_ext
      (fun a => by simpa using RingHom.congr_fun e.1 a) fun i => by simpa using e.2 i⟩).1 (el p _ _ B _ hp U.pad U.etale_and_subring I c u
    (MvPolynomial.eval₂Hom w τ) y (MvPolynomial.ringHom_ext (by simpa using h1) (by simpa using h2)))
theorem generators_lift_p (el : formal_etale_algebraic_uniqueness) (w : growth_condition_siegel_parabolic_covering p W) (U : presentation_data_pade_approximation_main p W m) : frame_structure_pade_approximation_main p U.t := fun B _ I c u x τ h => by
  obtain ⟨y, ⟨a, -, d⟩, un⟩ := adic_complete_unique_lift_witt_vector_factorization el w.1 U c u (x.comp U.j) τ ((mk I).comp x) (fun _ => rfl) fun i =>
    (Ideal.Quotient.eq.2 (h i)).symm
  exact ⟨y, ⟨fun f => Ideal.Quotient.eq.1 (a f), d⟩, fun y' e =>
    un y' ⟨fun f => Ideal.Quotient.eq.2 (e.1 f), teichmuller_unique_hausdorff u (exists_pth_power_mod_p w) fun f => e.1 _, e.2⟩⟩
theorem lift_p_extension (el : formal_etale_algebraic_uniqueness) (hp : p.Prime) (U : presentation_data_pade_approximation_main p W m) (p_lifts_to_ring : Lift p σ) (τ : Fin m → U.S) (h : ∀ i, τ i - U.t i ^ p ∈ project_onto_lie_g p U.S) :
    ∃ φ : U.S →+* U.S, Lift p φ ∧ φ.comp U.j = U.j.comp σ ∧ ∀ i, φ (U.t i) = τ i := by
  obtain ⟨y, e⟩ : ∃ y : U.S →+* U.S ⧸ project_onto_lie_g p U.S, ∀ f, y f = mk _ (f ^ p) := ⟨⟨⟨⟨fun f => mk _ (f ^ p), by simp⟩, fun a b => by
    simp [mul_pow]⟩, by simp [hp.ne_zero], fun a b => by
      obtain ⟨r, e⟩ := exists_add_pow_prime_eq hp a b
      show mk _ _ = mk _ _ + mk _ _
      rw [← map_add, Ideal.Quotient.eq, e, add_sub_cancel_left, mem_span_singleton]
      try simp only [mul_assoc]
      exact dvd_mul_right _ _⟩, fun _ => rfl⟩
  obtain ⟨φ, ⟨a, b⟩, -⟩ := adic_complete_unique_lift_witt_vector_factorization el hp U U.pad.2 (mem_span_singleton_self _) (U.j.comp σ) τ y (fun a => (e _).trans
    (Ideal.Quotient.eq.2 (by simpa using span_t_le_R_one U.j (p_lifts_to_ring a))).symm) fun i => (e _).trans (Ideal.Quotient.eq.2 (h i)).symm
  exact ⟨φ, fun f => Ideal.Quotient.eq.1 ((a f).trans (e f)), b⟩
theorem dual_basis_sum_identity (dt : ∀ i j, a.d i (a.t j) = if i = j then 1 else 0) (v : Fin m → vec_2 n R) (i) : ∑ j, a.d i (a.t j) • v j = v i := by
  simp [dt]
theorem ad_composition_map (d : jacobian_criterion_structure A) (v : vec_2 n A) : ad H.L A (d ∘ v) = (ad H.L A v).map d := by
  ext; simp [ad_formula_weight_support_and_adic_conditions, mul_comm]
theorem base_ideal {M : Type} [Ring M] {e a b s B C B' C' u v u' v' : M} (ha : a + e * B = B' * e) (hb : b + e * C = C' * e)
    (matrix_right_inverse : s + (b * B + e * u) = u' * e + B' * b) (matrix_left_inverse : s + (a * C + e * v) = v' * e + C' * a) (h : v - u = B * C - C * B) :
    (v' - u') * e = (B' * C' - C' * B') * e := by
  obtain rfl := eq_sub_of_add_eq ha
  obtain rfl := eq_sub_of_add_eq hb
  obtain rfl := eq_add_of_sub_eq h
  rw [sub_mul, ← sub_eq_iff_eq_add.2 matrix_right_inverse, ← sub_eq_iff_eq_add.2 matrix_left_inverse]; noncomm_ring
theorem exponential_map_ad (E : hypothesis_structure_nonzero_weights H μ A) (z : main_arithmetic_geometry_results H μ Λ Z) (d : jacobian_criterion_structure A) : (ex H Z).map d = ad H.L A (d ∘ Z) * ex H Z := by
  have z' : main_arithmetic_geometry_results H μ Λ (d ∘ Z) := fun i e => z i fun c => e ((congrArg d c).trans (map_zero d))
  have c : ad H.L A Z * ad H.L A (d ∘ Z) = ad H.L A (d ∘ Z) * ad H.L A Z := by rw [← sub_eq_zero, ← L.ad_antisymmetry_lie_algebra_adjoint_properties, E.ad_orthogonality z z', L.ad_zero_simultaneous_diagonalization_lie]
  have i : d (Ring.inverse 2) = 0 := by
    have := congrArg d E.iterate_R_ge_two
    rw [d.map_one_eq_zero, mul_two, map_add] at this
    rw [← one_mul (d _), ← E.iterate_R_ge_two, mul_assoc, two_mul, this, mul_zero]
  rw [ex, Matrix.map_add _ (map_add d), Matrix.map_add _ (map_add d), map_one_is_zero, Matrix.map_smul _ _ fun a => by simp [i], sq,
    almost_complex_lattice_automorphic.weight_decomposition_data.differential_matrix_data.derivation_matrix_product_levi, ← ad_composition_map, c, ← two_smul A, smul_smul, E.iterate_R_ge_two, mul_add, mul_add, mul_smul_comm, E.three_way_shifted_sum z' z z, smul_zero, add_zero,
    zero_add, mul_one, one_smul]
theorem exp_maps_into_group (E : hypothesis_structure_nonzero_weights H μ A) (z : main_arithmetic_geometry_results H μ ⊤ Z) : ex H Z ∈ algebraic_group_decomposition.G H ⊤ ⊤ := by
  have o : ∀ i, main_arithmetic_geometry_results H μ ⊤ (Pi.single i (Z i)) := fun i j e => by
    obtain rfl : j = i := by_contra fun c => e (Pi.single_eq_of_ne c _)
    exact z j (by rwa [Pi.single_eq_same] at e)
  have o' : ∀ i, ex H (Pi.single i (Z i)) ∈ algebraic_group_decomposition.G H ⊤ (⊤ : Subring A) := fun i => by
    by_cases c : Z i = 0
    · rw [c, Pi.single_zero, hypothesis_structure_nonzero_weights.complex_exponential_at_zero_equals_one]; exact one_mem _
    rw [show Pi.single i (Z i) = Z i • (Pi.single i 1 : vec_2 n A) by rw [← Pi.single_smul, smul_eq_mul, mul_one], ex, L.ad_smul_linear_bilinear_symplectic_bounds, smul_pow,
      smul_smul]
    exact algebraic_group_decomposition.differential_order.root_elem_in_group_G (algebraic_group_decomposition.differential_order.wt_dot_nu_ne_zero_implies_wt_ne_zero (ν := μ) (by rw [(z i c).1]; norm_num)) trivial trivial
  have : ∀ s : Finset (Fin n), main_arithmetic_geometry_results H μ ⊤ (∑ i ∈ s, Pi.single i (Z i)) ∧ ex H (∑ i ∈ s, Pi.single i (Z i)) ∈ algebraic_group_decomposition.G H ⊤ (⊤ : Subring A) :=
    fun s => Finset.sum_induction _ (fun v => main_arithmetic_geometry_results H μ ⊤ v ∧ ex H v ∈ algebraic_group_decomposition.G H ⊤ (⊤ : Subring A)) (fun _ _ a b =>
      ⟨vector_weight_support.add (S := {s | s ⬝ᵥ μ = -1 ∧ s ∈ (⊤ : algebraic_group_decomposition.lie_algebra_basis_structure l)}) a.1 b.1, E.exp_addition_formula a.1 b.1 ▸ mul_mem a.2 b.2⟩)
      ⟨fun _ e => (e rfl).elim, hypothesis_structure_nonzero_weights.complex_exponential_at_zero_equals_one (H := H) (A := A) ▸ one_mem _⟩ fun i _ => ⟨o i, o' i⟩
  exact Finset.univ_sum_single Z ▸ (this _).2
theorem regular_divisibility_cancellation (r : IsRegular (p : A)) (h : strict_weight_vanishing H μ (weight_condition_commute_frobenius p H μ A * g)) : strict_weight_vanishing H μ g := fun i j q =>
  (r.pow _).1 (((diagonal_mul _ _ _ _).symm.trans (h i j q)).trans (mul_zero _).symm)
theorem unit_exponential (E : hypothesis_structure_nonzero_weights H μ A) (h : weight_condition_and_lattice_diff H Λ g) (f : strict_weight_vanishing H μ g) : IsUnit (prod_X_sub_C H (-μ) g) :=
  nonsing_inv_nonsing_inv g (bounded_det_F h) ▸ E.neg_2.unit_det_neg_mu_implies_unit_inverse (action_inverse_id h) (by
    rw [neg_neg]; exact (isUnit_iff_isUnit_det _).1 (E.pred_implies_unit_det (action_inverse_id h) (product_inverse_in_S f (bounded_det_F h))))
theorem M_of (E : hypothesis_structure_nonzero_weights H μ A) (P : p_adic_complete_regular p A) (w : index_type_third_coproduct p H μ ⊤ G) (f : strict_weight_vanishing H μ G) :
    ∃ Z u, main_arithmetic_geometry_results H (-μ) ⊤ Z ∧ weight_condition_and_lattice_diff H (algebraic_group_decomposition.weight_ker_subgroup ⊤ μ) u ∧ commutes_with_all_tovs φ G (weight_condition_commute_frobenius p H μ A * u) (ex H Z) := by
  obtain ⟨k, g, matrix_right_inverse, matrix_left_inverse, g1, g2, c⟩ := E.lift_is_valuation P φ w (by
    obtain ⟨g, h, rfl⟩ := w
    exact det_product_identity_weight_support_and_adic_conditions (p := p) (g := g) ▸ (isUnit_iff_isUnit_det _).1 (unit_exponential E h (regular_divisibility_cancellation P.1 f)))
  obtain ⟨Z, ⟨z, integer_matrix_one⟩, -⟩ := E.neg_2.tower_one_lower_bound matrix_right_inverse (unit_exponential E matrix_right_inverse matrix_left_inverse)
  have hm := tag_of.2 ⟨bounded_mul_F matrix_right_inverse (E.neg_2.ex_mul_vec_eq_id z), relation_mul_limit_integral_valuation matrix_left_inverse (neg_neg μ ▸ (ex_filtered_and_weight_div (c := 0) P z).1), integer_matrix_one⟩
  have e : k * ex H Z * ex H (-Z) = k := by rw [mul_assoc, mul_eq_one_comm.1 (E.neg_2.ex_negation_inverse z), mul_one]
  generalize k * ex H Z = v at hm e
  rw [commutes_with_all_tovs] at c
  refine ⟨_, _, neg_preserves_membership z, bounded_mul_F (action_inverse_id (map_weight_support_and_adic_conditions_3 hm φ)) (bounded_mul_F (tag_of.2 ⟨g1, regular_divisibility_cancellation P.1 (cancel_2 matrix_left_inverse (bounded_det_F matrix_right_inverse).isRegular (c ▸ relation_mul_limit_integral_valuation (quotient_ker_map_first matrix_left_inverse φ) f)),
    g2⟩) hm), ?_⟩
  rw [commutes_with_all_tovs, ← mul_assoc, ← commutes_with_root_element (action_inverse_id (map_weight_support_and_adic_conditions_3 hm φ)), mul_assoc, mul_assoc, mul_assoc g, e, ← mul_assoc _ g, c, ← e, Matrix.map_mul,
    mul_assoc, nonsing_inv_mul_cancel_left _ _ (bounded_det_F (map_weight_support_and_adic_conditions_3 hm φ))]
def filter_add_step (a : matrix_inverse_data n m R) (x : R →+* A) (d : Fin m → jacobian_criterion_structure A) (φ : A →+* A) (G : sq_matrix n A) : matrix_inverse_data n m A :=
  ⟨fun i => x (a.t i), d, fun i => x ∘ a.A i, φ, G⟩
theorem hensel_lift_structure.pull (K : hensel_lift_structure p H μ) (ok : a.base_change_data p H μ Λ) (P : p_adic_complete_regular p A) (p_lifts_to_ring : Lift p φ) (etale_and_subring : frame_structure_pade_approximation_main p fun i => x (a.t i)) {d : Fin m → jacobian_criterion_structure A}
    (dt : ∀ i j, d i (x (a.t j)) = if i = j then 1 else 0) (f : is_eisenstein_conjugate p H a φ x G) : (filter_add_step a x d φ G).base_change_data p H μ Λ := by
  have := P.2
  have h : ∀ i f, d i (x f) = x (a.d i f) := fun i f => by
    rw [(lift_condition_for_members ok).error_bound_for_injective_evaluation (mem_span_singleton_self (p : A)) (d i) f]; simp [dt]
  refine ⟨⟨P, p_lifts_to_ring⟩, etale_and_subring, dt, fun i c e => ok.sub i c fun z => e ((congrArg x z).trans (map_zero x)), fun i j c => ?_,
    ok.global_lift_condition.imp fun e u => ?_, fun i => ?_, (K.wn ok P p_lifts_to_ring f).1⟩
  · show d i (x _) - d j (x _) = (ad H.L A (x ∘ _) *ᵥ (x ∘ _)) c
    rw [h, h, ← map_sub, ok.valuation_implies, map_ad_map, phi_mul_vec_compat]; rfl
  · have := u.map x
    rw [RingHom.map_det] at this; exact this
  · rw [← dual_basis_sum_identity (a := filter_add_step a x d φ G) dt (filter_add_step a x d φ G).A i]; exact (K.wn ok P p_lifts_to_ring f).2 _
variable (H) in
def degree_sequence (a : matrix_inverse_data n m R) (Z : vec_2 n R) (G : sq_matrix n R) : matrix_inverse_data n m R := ⟨a.t, a.d, fun i => ex H Z *ᵥ a.A i + a.d i ∘ Z, a.φ, G⟩
theorem lift_is_valuation {a : matrix_inverse_data n m A} (E : hypothesis_structure_nonzero_weights H μ A) (ok : a.base_change_data p H μ ⊤) (z : main_arithmetic_geometry_results H (-μ) ⊤ Z) (w : index_type_third_coproduct p H μ ⊤ G) (c : commutes_with_all_tovs a.φ a.G G (ex H Z)) :
    (degree_sequence H a Z G).base_change_data p H μ ⊤ ∧ ∀ d, derivation_compatibility_condition_p_adic_valuation_galois_2 H a (degree_sequence H a Z G) d (.id A) (.id A) (ex H Z) := by
  have := ok.pad.1.2
  have u := E.neg_2.ex_negation_inverse z
  have h : ∀ i, (ex H Z).map (a.d i) + ex H Z * ad H.L A (a.A i) = ad H.L A ((degree_sequence H a Z G).A i) * ex H Z := fun i => by
    rw [exponential_map_ad E.neg_2 z, (E.neg_2.ex_mul_vec_eq_id z).1.2, ← add_mul, ← L.ad_additive_adjoint_structure_constants, add_comm]; rfl
  have fl : ∀ (x : A →+* A) d, derivation_compatibility_condition_p_adic_valuation_galois_2 H a (degree_sequence H a Z G) d x x ((ex H Z).map x) := fun x =>
    (lift_condition_for_members ok).flat_map_eq (η := .id A) (mem_span_singleton_self (p : A)) fun i => by
      show _ + _ * ad _ _ (∑ j, a.d i (a.t j) • a.A j) = ad _ _ (∑ j, a.d i (a.t j) • (degree_sequence H a Z G).A j) * _
      rw [dual_basis_sum_identity ok.dt, dual_basis_sum_identity ok.dt, h]
  have cm : ∀ i j, ((ex H Z).map (a.d i)).map (a.d j) = ((ex H Z).map (a.d j)).map (a.d i) := fun i j => Matrix.ext fun b c =>
    sub_eq_zero.1 (((lift_condition_for_members ok).error_bound_for_injective_evaluation (x := .id A) (mem_span_singleton_self (p : A)) ⁅a.d j, a.d i⁆ _).trans (by
      simp [Derivation.commutator_apply, ok.dt, apply_ite (a.d _)]))
  have pair_relation_preserves_integrality : ∀ i j, a.d i ∘ (degree_sequence H a Z G).A j - a.d j ∘ (degree_sequence H a Z G).A i = ad H.L A ((degree_sequence H a Z G).A i) *ᵥ (degree_sequence H a Z G).A j := fun i j => by
    have k := fun i j => congrArg (·.map (a.d j)) (h i)
    simp only [Matrix.map_add _ (map_add (a.d _)), almost_complex_lattice_automorphic.weight_decomposition_data.differential_matrix_data.derivation_matrix_product_levi] at k
    refine E.inj ((E.neg_2.ex_mul_vec_eq_id z).1.1.mul_right_cancel ?_)
    rw [L.ad_subtractive_simultaneous_diagonalization_lie, ad_composition_map, ad_composition_map, L.ad_antisymmetry_lie_algebra_adjoint_properties]
    exact base_ideal (h i) (h j) (k i j) (cm j i ▸ k j i) (by
      rw [← ad_composition_map, ← ad_composition_map, ← L.ad_subtractive_simultaneous_diagonalization_lie, ← L.ad_antisymmetry_lie_algebra_adjoint_properties]; exact congrArg _ (funext (ok.valuation_implies i j)))
  have global_lift_condition : ∀ i c, H.wt c ⬝ᵥ μ = -1 → (degree_sequence H a Z G).A i c = a.A i c := fun i c q => by
    show (ex H Z *ᵥ a.A i) c + a.d i (Z c) = _
    rw [show Z c = 0 from by_contra fun e => by
      have := (z c e).1
      rw [dotProduct_neg] at this; omega, map_zero, add_zero, ← add_sub_cancel 1 (ex H Z), add_mulVec, one_mulVec, Pi.add_apply,
      add_eq_left]
    refine Finset.sum_eq_zero (s := .univ) (f := fun j => (ex H Z - 1) c j * a.A i j) fun j _ =>
      mul_eq_zero_of_left (zero_dvd_iff.1 ((ex_filtered_and_weight_div ok.pad.1 z).2 c j ?_)) _
    have := abs_le.1 (E.w j)
    rw [dotProduct_neg, dotProduct_neg]; omega
  refine ⟨⟨ok.pad, ok.etale_and_subring, ok.dt, fun _ _ _ => trivial, fun i j => congrFun (pair_relation_preserves_integrality i j), ok.global_lift_condition.imp fun e q => by
    simpa only [fun i j => global_lift_condition i (e j).1 (e j).2.1] using q, fun i => ?_, w⟩, fl _⟩
  have := flat_mul_right (hensel_lift_symmetry (g := ex H Z) (fl (.id A) _) u) (flat_mul_right (derivative_transition_matrix ok i) (fl a.φ _))
  rw [← show _ = _ from c, mul_assoc, mul_eq_one_comm.1 u, mul_one] at this
  rw [← dual_basis_sum_identity ok.dt (degree_sequence H a Z G).A i]; exact this

namespace hensel_lift_structure
variable (K : hensel_lift_structure p H μ) (ok : a.base_change_data p H μ ⊤)
include K ok
theorem dual_pair_sum_mul_invariance (I : lifting_data_pade_approximation_main p H μ σ k a U) (z : U.S →+* A) (P : p_adic_complete_regular p A) (p_lifts_to_ring : Lift p φ) (f : is_eisenstein_conjugate p H a φ (z.comp I.x) G) :
    strict_weight_vanishing H μ G ↔ z.comp I.c.φ = φ.comp z := by
  have := P.2
  obtain ⟨⟨e1, -⟩, e2, -, G₀, f_i_nonzero, c⟩ := I.fr
  obtain ⟨o, -, u, u1, -, double_submodule_via_product⟩ := I.ok
  have g_at_base : strict_weight_vanishing H μ (G₀.map z) := by
    have d := bounded_det_F (map_weight_support_and_adic_conditions_3 (property_z_monotone_in_R e1) I.c.φ)
    rw [← nonsing_inv_mul_cancel_left _ G₀ d, ← show _ = _ from c, double_submodule_via_product]
    exact quotient_ker_map_first (relation_mul_limit_integral_valuation (product_inverse_in_S (quotient_ker_map_first e2 _) d) (relation_mul_limit_integral_valuation (relation_mul_limit_integral_valuation (diagonal_satisfies_relation _) (tag_of.1 u1).2.1) e2)) z
  refine ⟨fun h => ?_, fun e => (K.unique_G_for_lift ok P p_lifts_to_ring _).unique (hensel_lift_ring_morphism_transfer f_i_nonzero z e.symm) f ▸ g_at_base⟩
  have r := regular_det_of_regular_p P.1 ((K.h_mu_property P).pair_implies_triple_at_one (map_preservation_p_adic_approximation_main_3 (K.wn ok U.pad o.pad.2 f_i_nonzero).1 z))
  have product_height := lift_ring_homomorphism_compat (x := z) p_lifts_to_ring o.pad.2
  obtain ⟨Y, t, -⟩ := K.unique_transition_matrix ok P (x := (z.comp I.c.φ).comp I.x) (x' := (φ.comp z).comp I.x) fun f => product_height _
  obtain ⟨covering_property_fast_growing_bounds_algebraic, t0, rfl⟩ := f_i_nonzero
  obtain rfl : Y * (covering_property_fast_growing_bounds_algebraic * a.G.map I.x).map z = G := (K.unique_G_for_lift ok P p_lifts_to_ring _).unique ⟨_, K.cocycle_property ok P (lift_ideal_map z (span_t_le_R_one z) t0) t, by
    rw [Matrix.map_mul, mul_assoc]; rfl⟩ f
  have q := K.gl_int_to_matrix_R (Z := 0) ok P (fun _ e => (e rfl).elim) ((z.comp I.c.φ).comp I.x)
  simp only [smul_zero, hypothesis_structure_nonzero_weights.complex_exponential_at_zero_equals_one, mul_one] at q
  have q := q.unique ⟨t.1, Y, t, cancel_2 g_at_base r h⟩ ⟨(K.identity_lift_relation ok P _).1, 1, K.identity_lift_relation ok P _, diagonal_satisfies_relation _⟩
  exact (frame_structure_pade_approximation_main.ext o.etale_and_subring (mem_span_singleton_self _) product_height fun i => by
    rw [(I.block_embed i).2, ← (I.block_embed i).1]; exact RingHom.congr_fun q _).symm
variable (el : formal_etale_algebraic_uniqueness) (twisted_eval_hom : p_henselian_dual_basis) (w : growth_condition_siegel_parabolic_covering p W) (p_lifts_to_ring : Lift p σ)
include el twisted_eval_hom w p_lifts_to_ring
theorem existence_of_lift_from_unit (x : R →+* U.S) (block_embed : ∀ i, x (a.t i) = U.t i) (u : IsUnit (restricted_submatrix_determinant H μ (a.G.map x))) :
    ∃ I : lifting_data_pade_approximation_main p H μ σ 0 a U, I.x = x := by
  have P := U.pad
  have E := K.h_mu_property P
  have := P.2
  obtain ⟨g, g1, g2⟩ := map_preservation_p_adic_approximation_main_3 ok.wn x
  obtain ⟨Z, ⟨z, integer_matrix_one⟩, -⟩ := E.tower_one_lower_bound (action_inverse_id g1) (E.unit_det_neg_mu_implies_unit_inverse g1 (by rwa [g2, det_product_identity_weight_support_and_adic_conditions] at u))
  obtain ⟨x', ⟨product_height, Y, t, one_le_y_x⟩, -⟩ := K.gl_int_to_matrix_R ok P z (x.comp a.φ)
  obtain ⟨φ, f1, f2, l_fixes_vector_c⟩ := lift_p_extension el K.hp U p_lifts_to_ring (fun i => x' (a.t i)) fun i => by
    simpa [block_embed] using add_mem (product_height (a.t i)) (Ideal.mem_comap.1 (span_t_le_R_one x (ok.pad.2 (a.t i))))
  obtain rfl : φ.comp x = x' := frame_structure_pade_approximation_main.ext ok.etale_and_subring (mem_span_singleton_self (p : U.S)) (fun f => by
    simpa using sub_mem (lift_ring_homomorphism_compat (x := x) f1 ok.pad.2 f) (product_height f)) fun i => (congrArg φ (block_embed i)).trans (l_fixes_vector_c i)
  have f : is_eisenstein_conjugate p H a φ x (Y * a.G.map x) := ⟨Y, t, rfl⟩
  have constraint_function : strict_weight_vanishing H μ (Y * a.G.map x) := cancel_2 integer_matrix_one (bounded_det_F (bounded_mul_F (action_inverse_id g1) (E.ex_mul_vec_eq_id z))).isRegular (by
    rw [g2, mul_assoc, mul_assoc, mul_nonsing_inv_cancel_left _ _ (bounded_det_F g1), E.mul_ex_right z, ← mul_assoc]; exact relation_mul_limit_integral_valuation one_le_y_x (diagonal_satisfies_relation _))
  obtain ⟨Z, v, z, v1, c⟩ := M_of (φ := φ) E P (K.wn ok P f1 f).1 constraint_function
  obtain ⟨-, d, hd, -⟩ := twisted_eval_hom p W m U w
  obtain ⟨o, fl⟩ := lift_is_valuation E (K.pull ok P f1 ((funext block_embed).symm ▸ generators_lift_p el w U) (fun i j => (block_embed j).symm ▸ (hd i).2 j) f) z
    ⟨_, (tag_of.1 v1).1, rfl⟩ c
  exact ⟨⟨x, _, ex H Z, fun i => ⟨block_embed i, block_embed i⟩, ⟨o, f2, v, v1, fun _ _ => mem_span_singleton.2 ((pow_zero (p : U.S)).symm ▸ one_dvd _),
    rfl⟩, ⟨(E.neg_2.ex_mul_vec_eq_id z).1, fun _ _ s => E.ex_base_change s Z ▸ exp_maps_into_group (E.neg_2.map s) fun i e => z i fun q =>
      e ((congrArg s q).trans (map_zero s))⟩, neg_neg μ ▸ (ex_filtered_and_weight_div (c := 0) P z).1, fl, _, f, c⟩, rfl⟩
omit ok in
theorem lift_compatibility_with_morphism (I : lifting_data_pade_approximation_main p H μ σ k a U) (V : presentation_data_pade_approximation_main p W m) (π : U.S →+* V.S) (h : parabolic_automorphism_structure U V π) : ∃ I', I.coprime_polynomial_existence I' π := by
  have := V.pad.2
  obtain ⟨⟨e1, e0⟩, e2, fl, G₀, f_i_nonzero, c⟩ := I.fr
  obtain ⟨o, -, u, u1, u0, double_submodule_via_product⟩ := I.ok
  have block_embed := fun i => (congrArg π (I.block_embed i).2).trans (h.2 i)
  obtain ⟨φ, f1, f2, l_fixes_vector_c⟩ := lift_p_extension el K.hp V p_lifts_to_ring (fun i => π (I.c.φ (I.c.t i))) fun i => by
    simpa [block_embed] using span_t_le_R_one π (o.pad.2 (I.c.t i))
  have e : φ.comp π = π.comp I.c.φ := frame_structure_pade_approximation_main.ext o.etale_and_subring (mem_span_singleton_self _) (lift_ring_homomorphism_compat f1 o.pad.2) fun i =>
    (congrArg φ (block_embed i)).trans (l_fixes_vector_c i)
  obtain ⟨-, d, hd, -⟩ := twisted_eval_hom p W m V w
  have perm_h : ∀ δ, derivation_compatibility_condition_p_adic_valuation_galois_2 H a I.c δ (π.comp I.x) π (I.e.map π) := fun δ => hensel_lift_symmetry ((lift_condition_for_members o).flat_map_eq (mem_span_singleton_self (p : V.S))
    (fun i => hensel_lift_symmetry (fl _) (nonsing_inv_mul _ (bounded_det_F (property_z_monotone_in_R e1)))) δ) (by
      rw [← Matrix.map_mul, mul_nonsing_inv _ (bounded_det_F (property_z_monotone_in_R e1)), Matrix.map_one _ (map_zero π) (map_one π)])
  exact ⟨⟨π.comp I.x, filter_add_step I.c π d φ (I.c.G.map π), I.e.map π, fun i => ⟨(congrArg π (I.block_embed i).1).trans (h.2 i), block_embed i⟩,
    ⟨K.pull o V.pad f1 ((funext block_embed).symm ▸ generators_lift_p el w V) (fun i j => (block_embed j).symm ▸ (hd i).2 j) (K.compatibility_of_G_with_map o V.pad e), f2, _, map_weight_support_and_adic_conditions_3 u1 π,
      map_preserves_congruence_witt_vector_factorization u0 π, show I.c.G.map π = _ by rw [double_submodule_via_product, Matrix.map_mul, map_weight_support_and_adic_conditions_4]⟩, ⟨(map_weight_support_and_adic_conditions_3 (property_z_monotone_in_R e1) π).1, fun F _ s => e0 F (s.comp π)⟩,
    quotient_ker_map_first e2 π, perm_h, _, hensel_lift_ring_morphism_transfer f_i_nonzero π e, phi_galois_ring_map_compat c π e⟩, h, rfl, rfl, e, rfl, fun _ => rfl⟩
end hensel_lift_structure
theorem existence_lift_and_compatibility_witt_vector_factorization (el : formal_etale_algebraic_uniqueness) (twisted_eval_hom : p_henselian_dual_basis) : main_inductive_statement_pade_approximation_main := hensel_lift_induction_scheme fun _ _ _ _ _ _ _ K _ _ _ _ ok _ _ e _ _ w p_lifts_to_ring => by
  subst e
  exact ⟨K.existence_of_lift_from_unit ok el twisted_eval_hom w p_lifts_to_ring, fun _ I => ⟨K.lift_compatibility_with_morphism el twisted_eval_hom w p_lifts_to_ring I, fun _ _ _ z _ => K.dual_pair_sum_mul_invariance ok I z⟩⟩

end almost_complex_lattice_automorphic.pade_approximation_main.matrix_determinant_diophantine_approximation
