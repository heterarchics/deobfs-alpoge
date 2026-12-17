import Proofs.approximation_properties

set_option autoImplicit false
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 200000
noncomputable section
namespace fast_growing_bounds_algebraic.C.submodule_join_and_sequence
open Matrix MvPolynomial almost_complex_lattice_automorphic almost_complex_lattice_automorphic.evaluation_subspace almost_complex_lattice_automorphic.evaluation_subspace.P fast_growing_bounds_algebraic.K fast_growing_bounds_algebraic.tower_exp_and_integral_bounds
open arithmetic_galois_representation_data (structure_equiv_lift algebraic_closure_Q_in_C arithmetic_data_structure_arithmetic_galois_representation_data)
open M (variable_radius_two galois_analytic_division_framework bounded_integral_matrix multiplicative_submultiplicative closure_under_transitivity)
theorem sc_step_preservation {s : Sc} {j k : ℕ} {α β γ : Type} [derivation_basis_structure ℂ α] [derivation_basis_structure ℂ β] [derivation_basis_structure ℂ γ] {a : α} {u : β} (r1 : closure_under_transitivity s.F) (f : β → γ)
    [h : strong_transcendental_witness ℂ s (fun p : (α × β) × ℂ => f p.1.2) j] (hu : triangular_group_structure ℂ (s.tower_10_pow_100 k) a u) (l : j + 2 ≤ k := by omega) : triangular_group_structure ℂ (s.tower_10_pow_100 (k + 1)) a (f u) := fun x =>
  definable_x r1 (fun u t => t - derivation_basis_structure.e (K := ℂ) (f u) x) (h := transcendental_witness.sub_2 (i := j) (j := j) (h := transcendental_witness.snd (h := transcendental_witness.id' (h := ⟨h.p.c⟩))) (h' := ⟨h.p.c, K.P.co h.p.h x⟩))
    hu (sub_self _) ⟨derivation_basis_structure.e (K := ℂ) (f u) x + 1, by simp⟩ (by omega) ()
theorem coordinate_growth_bound {A : Type} [CommRing A] {N n : ℕ} {P : subspace_data_structure A N n} (ok : P.base_change_data) (i : Fin n) (r : vec_2 N A) :
    (of fun j => (P.d i ∘ r + r ᵥ* P.Γ i) ᵥ* P.c j) = (of fun j => r ᵥ* P.c j).map (P.d i) + (of fun j => r ᵥ* P.c j) * P.Γ i +
      (P.Γ i)ᵀ * of fun j => r ᵥ* P.c j := Matrix.ext fun j => congrFun <| by
  have a : P.d i ∘ (r ᵥ* P.c j) = (P.d i ∘ r) ᵥ* P.c j + r ᵥ* (P.c j).map (P.d i) := funext fun k => by
    simp [vecMul, dotProduct, Finset.sum_add_distrib, mul_comm, add_comm]
  have b : (P.Γ i)ᵀ j ᵥ* (of fun j => r ᵥ* P.c j) = r ᵥ* ad_equivariance P.c ((P.Γ i)ᵀ j) := funext fun k => by
    simp only [vecMul, dotProduct, ad_equivariance, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, of_apply, Finset.mul_sum, mul_left_comm (r _)]
    exact Finset.sum_comm
  change (_ + _) ᵥ* P.c j = P.d i ∘ (r ᵥ* P.c j) + (r ᵥ* P.c j) ᵥ* P.Γ i + (P.Γ i)ᵀ j ᵥ* of fun j => r ᵥ* P.c j
  rw [a, b, add_vecMul, vecMul_vecMul, vecMul_vecMul, eq_add_of_sub_eq (ok.shift_deriv i j), vecMul_add, vecMul_add]
  abel
theorem short_list_surjection {n : ℕ} : ∀ w : List (Fin n), w.length ≤ 3 → ∃ u, ∀ b, log_ratio_expr (u, b) = w := fun
  | [], _ => ⟨![none, none, none], fun _ => rfl⟩
  | [i], _ => ⟨![some i, none, none], fun _ => rfl⟩
  | [i, j], _ => ⟨![some i, some j, none], fun _ => rfl⟩
  | [i, j, k], _ => ⟨![some i, some j, some k], fun _ => rfl⟩
variable {F : ℕ → ℕ} {T : structure_equiv_lift} {m : T.main_structure_graded_algebra_evaluation_complex} {R n N : ℕ} {ξ : T.X} {ε : T.F →+* ℂ}
theorem eval_at_point_valuation_approximation_transfer (m0 : galois_analytic_division_framework m R) {f} (h : multiplicative_submultiplicative m R f) (x) : triangular_group_structure ℂ (A 1 R) (variable_radius_two m x) (T.ev x f) := by
  classical
  obtain ⟨P, p, rfl⟩ := h
  exact single_generator_satisfies_condition m0.1 m0.2.1 (P := map (algebraMap algebraic_closure_Q_in_C ℂ) P) (Q := C ((1 : ℤ) : ℂ)) ⟨(Finset.sup_mono (support_map_subset _ _)).trans p.1, fun α => by
    rw [coeff_map]; exact K.P.algebraic_element_preserved_forward _ (p.2 α)⟩ (constant_polynomial_valuation (alpha_k_is_integer (Int.ofNat_le.2 (K.P.iterate_R_ge_two m0.1 (k := 1))) (K.P.iterate_R_ge_two m0.1))) (by simp)
      (by rw [eval_C, Int.cast_one, mul_one, eval_map, comp_aeval_apply]; rfl)

theorem computable_list_tail (g : fast_growing_structure F) (r1 : closure_under_transitivity F) (en : M.main_conclusion_algebraic_characterization F) (gamma_existence_2 : property_preservation F) (iterate_f_bound : bilinear_evaluation_property F) (kl : morphism_scalar_multiple) {D : data_bundle_almost_complex_lattice_automorphic} {o : arithmetic_data_structure_arithmetic_galois_representation_data T D} {K : galois_descent_framework.matrix_inverse_data D} {μ : main_structure_frame_derivation_lift K} {ψ}
    {a₀ a : local_chart_structure_nonvanishing_interpolation m n} {c₀ c : evaluation_subspace.derivation_basis_structure μ n} {L : Subring T.F} {P : subspace_data_structure L N n} {𝓔 e e' f} {v v' : List (Fin n)}
    {w : Fin N → List (Fin n)} {b : Fin N → Fin n} (ms : bounded_integral_matrix m R) (span_of_algebra_map_image : frame_ring_homomorphism_structure μ o m ψ) (gp : height_growth_structure ξ ε)
    (h₀ : ∀ b, ψ (a₀.t b) = c₀.t b ∧ ∀ f, ψ (a₀.d b f) = c₀.δ b (ψ f)) (h : ∀ b, ψ (a.t b) = c.t b ∧ ∀ f, ψ (a.d b f) = c.δ b (ψ f))
    (i₀ : a₀.monotone_predicate_le ξ) (ia : a.monotone_predicate_le ξ) (hN : N ≤ R) (ok : P.base_change_data) (hs : a₀.compatibility_condition_extension_data_boundedness P) (re : Real c₀ P (ψ.comp L.subtype) 𝓔)
    (hw : ∀ i, List.length (w i) ≤ 2 ∧ P.cons_vector (w i) (b i) = Pi.single i 1) (rj : triangular_group_structure ℂ R (variable_radius_two m ξ) (of fun (u : boolean_formula n) k => ε (P.cons_vector (log_ratio_expr u) u.2 k)))
    (l : v.length ≤ 3) (l' : v'.length ≤ 3) (hf : ψ f = inner_product_of_Z_up c v e v' e') (matrix_compatibility_under_map : morphism_compatibility_structure R m a (fun _ => True) f) :
    morphism_compatibility_structure (F^[50] R) m a (multiplicative_submultiplicative m (F^[50] R)) f := by
  obtain ⟨s, rfl, norm_at_infty, a2, a1, h_shift_result⟩ : ∃ s : Sc, s.F = F ∧ (∀ k, R ≤ s.tower_10_pow_100 k) ∧ (∀ x, A 2 x ≤ s.F x) ∧ A 1 R ≤ s.tower_10_pow_100 1 ∧ s.tower_10_pow_100 50 = F^[50] R :=
    ⟨sc_from_growth g ms.1.1, rfl, fun _ => (sc_from_growth g ms.1.1).up (i := 0), infl_bound_via_A g (n := 1) (by omega), infl_bound_via_A g (n := 1) (by omega) R, rfl⟩
  obtain ⟨d, d1, Φ, d2, -, d3, D4_vec_mul_injective⟩ := matrix_compatibility_under_map
  obtain ⟨p, hp⟩ := short_list_surjection v l
  obtain ⟨p', hp'⟩ := short_list_surjection v' l'
  obtain ⟨η, he, hε⟩ := exists_ring_hom_extending_ev gp
  obtain ⟨matrix_right_inverse, matrix_left_inverse⟩ := kl D K μ n c₀ N L P _ 𝓔 re
  have := sc_reaches_class.mk (ms.1.2.1.trans (norm_at_infty 0))
  have := sc_reaches_class.mk (a.hn.trans_le (ms.1.2.2.2.1.trans (norm_at_infty 0)))
  have := sc_reaches_class.mk (hN.trans (norm_at_infty 0))
  have := sc_reaches_class.mk (d1.trans (norm_at_infty 0))
  have en := fun k => en T m _ (monotone_in_ring_extension ms.1 (norm_at_infty k))
  let φ := ε.comp L.subtype
  have transpose_J_fromRows_identity : ∀ w b, w.length ≤ 3 → ∀ k, triangular_group_structure ℂ (s.tower_10_pow_100 k) (variable_radius_two m ξ) fun i => φ (P.cons_vector w b i) := fun w b q k => by
    obtain ⟨u, q⟩ := short_list_surjection w q
    rw [← q b]; exact boundedness_monotone_in_radius (fun j => rj ((u, b), j)) (norm_at_infty k)
  have h_triangular_group : ∀ i k, triangular_group_structure ℂ (s.tower_10_pow_100 k) (variable_radius_two m ξ) ((P.Γ i).map φ) := fun i k => sparse_quadratic_pointwise_iff fun r => by
    have := transpose_J_fromRows_identity (i :: w r) (b r) (Nat.succ_le_succ (hw r).1) k
    rwa [show P.cons_vector (i :: w r) (b r) = P.Γ i r from Eq.trans (congrArg (fun x => P.d i ∘ x + x ᵥ* P.Γ i) (hw r).2) (funext fun j => by
      simp [Pi.single_apply, apply_ite (P.d i)])] at this
  have height_of_evaluation : ∀ k i (x : L), triangular_group_structure ℂ (s.tower_10_pow_100 k) (variable_radius_two m ξ) (ε x) → triangular_group_structure ℂ (s.tower_10_pow_100 (k + 1)) (variable_radius_two m ξ) (ε (P.d i x)) := fun k i x q => by
    rw [(hs i).2, s.bounded_succ_instance]; exact gamma_existence_2 T m _ (monotone_in_ring_extension ms.1 (norm_at_infty k)) ξ ε gp n a₀ i x i₀ q
  have tt : ∀ w b, triangular_group_structure ℂ (s.tower_10_pow_100 (2 * List.length w + 26)) (variable_radius_two m ξ) ((of fun j => P.cons_vector w b ᵥ* P.c j).map φ) := fun w b => by
    induction w with
    | nil =>
      convert sc_step_preservation r1 (fun (q : (Fin n → Fin N → ℂ) × (Fin n → Fin N → ℂ)) => of fun j k => ∑ i, (q.1 i k * q.2 i j - q.1 i j * q.2 i k))
        (approximable_pair (sparse_quadratic_pointwise_iff fun i => transpose_J_fromRows_identity [] i (by simp) 25) (sparse_quadratic_pointwise_iff fun i => transpose_J_fromRows_identity [i] b (by simp) 25)) using 1
      exact Matrix.ext fun j k => (congrArg φ ((ψ.injective.comp Subtype.val_injective) (matrix_left_inverse b j k))).trans (by
        simp only [map_sum, map_sub, map_mul]; rfl)
    | cons i w ih =>
      rw [show P.cons_vector (i :: w) b = P.d i ∘ P.cons_vector w b + P.cons_vector w b ᵥ* P.Γ i from rfl, coordinate_growth_bound ok]
      generalize (of fun j => P.cons_vector w b ᵥ* P.c j) = t at ih ⊢
      have u : triangular_group_structure ℂ (s.tower_10_pow_100 (2 * w.length + 26 + 1)) (variable_radius_two m ξ) ((t.map (P.d i)).map φ) := fun p => height_of_evaluation _ i (t p.1 p.2.1) (fun _ => ih p) ()
      rw [Matrix.map_add _ (map_add φ), Matrix.map_add _ (map_add φ), Matrix.map_mul, Matrix.map_mul, transpose_map]
      have := sc_step_preservation r1 (fun q : sq_matrix N ℂ × sq_matrix N ℂ × sq_matrix N ℂ => q.1 + q.2.1 * q.2.2 + q.2.2ᵀ * q.2.1) (approximable_pair u (approximable_pair (boundedness_monotone_in_radius ih s.up) (h_triangular_group i _)))
      dsimp only at this
      exact boundedness_monotone_in_radius this (s.up (by rw [List.length_cons]; omega))
  have complex_analytic_bound : triangular_group_structure ℂ (s.tower_10_pow_100 30) (variable_radius_two m ξ) fun j => (P.c j).map φ := sparse_quadratic_pointwise_iff fun j => sparse_quadratic_pointwise_iff fun i => by
    have := boundedness_monotone_in_radius (tt (w i) (b i)) (s.up (j := 30) (by have := (hw i).1; omega))
    simp only [(hw i).2, single_one_vecMul] at this
    exact fun k => this (j, k)
  obtain ⟨Y, one_le_y_x, y2⟩ : ∃ Y : sq_matrix N T.F, (of fun i j => ((P.c i * P.c j).trace : T.F)) * Y = 1 ∧ 𝓔 * (transpose_relation D.L μ.M)⁻¹ * 𝓔ᵀ = Y.map ψ := by
    have u := mul_nonsing_inv (of fun i j => ((P.c i * P.c j).trace : T.F)) (Ne.isUnit fun z => (isUnit_det_of_left_inverse matrix_right_inverse).ne_zero
      (((congrArg ψ z).symm.trans (ψ.map_det _)).symm.trans (map_zero ψ)))
    exact ⟨_, u, left_inv_eq_right_inv matrix_right_inverse ((map_mul ψ.mapMatrix _ _).symm.trans ((congrArg _ u).trans (map_one _)))⟩
  have norm_via_algebra_map : triangular_group_structure ℂ (s.tower_10_pow_100 33) (variable_radius_two m ξ) (Y.map ε) := sparse_quadratic_pointwise_iff fun i => sparse_quadratic_pointwise_iff fun j => approximable_matrix_inverse_entry r1 a2 (k := 31) (fun i j => by
    convert sc_step_preservation r1 (fun q : Fin N → sq_matrix N ℂ => (q i * q j).trace) complex_analytic_bound using 1
    exact (AddMonoidHom.map_trace φ _).trans (congrArg _ Matrix.map_mul)) ((map_mul ε.mapMatrix _ _).symm.trans ((congrArg _ one_le_y_x).trans (map_one _))) i j
  have q_bracket_bound : matrix_degree_bounded.le_pow_base_bound (o.mat 1) = 1 := (congrArg _ (map_one _)).trans (map_one (Rat.castHom ℂ).mapMatrix)
  obtain ⟨κ, t1, -, t2⟩ := iterate_f_bound T m _ (monotone_in_ring_extension ms.1 (norm_at_infty 10)) ξ ε gp D o K μ ψ n a₀ a c₀ c 1 .refl span_of_algebra_map_image
    (fun b => ⟨(h₀ b).1, (h b).1, fun f => ⟨(h₀ b).2 f, (h b).2 f⟩⟩) (fun x => ⟨fun y => by rw [q_bracket_bound, one_mulVec]; rfl, fun y _ => by
      rw [map_one, almost_complex_lattice_automorphic.L.coe_matrix_one, one_mulVec]; exact ⟨Iff.rfl, fun _ => rfl⟩⟩)
    (fun j => by rw [inv_one, map_one]; exact s.bounded_succ_instance 9 ▸ (en 9 _).1 ξ gp.1 (relation_component_wise j)) i₀ ia
  obtain ⟨X, hX⟩ : ∃ X, X = of κ * of fun (u : boolean_formula n) k => (P.cons_vector (log_ratio_expr u) u.2 k : T.F) := ⟨_, rfl⟩
  have sum_bounded_by_next_growth : ∀ u, c.row (log_ratio_expr u) u.2 = (X.map ψ * 𝓔) u := fun u => by
    have := t2 u
    rw [q_bracket_bound, Matrix.map_one _ (map_zero _) (map_one _), vecMul_one] at this
    rw [hX, Matrix.map_mul, Matrix.mul_assoc]
    exact this.trans (funext fun k => (Finset.sum_apply _ _ _).trans (Finset.sum_congr rfl fun u _ => congrArg _ (congrFun (ring_hom_row_dot_product_identity re _ _) k).symm))
  have opaque_implication_3 : f = (X * Y * Xᵀ) (p, e) (p', e') := ψ.injective (by
    rw [hf, inner_product_of_Z_up, ← hp e, ← hp' e', sum_bounded_by_next_growth (p, e), sum_bounded_by_next_growth (p', e'), dotProduct_mulVec]
    refine congrFun₂ (show X.map ψ * 𝓔 * (transpose_relation D.L μ.M)⁻¹ * (X.map ψ * 𝓔)ᵀ = (X * Y * Xᵀ).map ψ from ?_) (p, e) (p', e')
    simp only [Matrix.map_mul, transpose_map, ← y2, transpose_mul, Matrix.mul_assoc])
  have implies_four_properties : triangular_group_structure ℂ (s.tower_10_pow_100 34) (variable_radius_two m ξ) (ε f) := by
    convert sc_step_preservation r1 (fun q : Matrix (boolean_formula n) (boolean_formula n) ℂ × Matrix (boolean_formula n) (Fin N) ℂ × sq_matrix N ℂ => (q.1 * q.2.1 * q.2.2 * (q.1 * q.2.1)ᵀ) (p, e) (p', e'))
      (approximable_pair (u := (of κ).map ε) (boundedness_monotone_in_radius t1 ((s.bounded_succ_instance 10).ge.trans s.up)) (approximable_pair (boundedness_monotone_in_radius rj (norm_at_infty 33)) norm_via_algebra_map)) using 1
    refine (congrArg ε opaque_implication_3).trans (congrFun₂ (show (X * Y * Xᵀ).map ε = _ from ?_) _ _)
    simp only [hX, Matrix.map_mul, transpose_map]; rfl
  have implies_conjunction_of_properties : triangular_group_structure ℂ (s.tower_10_pow_100 35) (variable_radius_two m ξ) (T.ev ξ Φ) := by
    rw [← he, ← D4_vec_mul_injective, map_mul η, map_pow η, he, hε, map_mul (T.ev ξ)]
    have := sc_step_preservation r1 (fun q : ℂ × ℂ × ℂ => q.1 * (q.2.1 * q.2.2) ^ d) (approximable_pair implies_four_properties (approximable_pair (relation_component_wise (z := variable_radius_two m ξ) (a.I 0))
      (boundedness_monotone_in_radius (eval_at_point_valuation_approximation_transfer ms.1 (ms.2 a.I) ξ) (a1.trans s.up))))
    exact this
  have := sc_reaches_class.mk (ms.1.2.2.2.1.trans (norm_at_infty 0))
  have := sc_reaches_class.mk (ms.1.2.2.2.2.1.trans (norm_at_infty 0))
  exact ⟨d, d1.trans ((norm_at_infty 50).trans_eq h_shift_result), Φ, d2, (((en 36 Φ).2 (s.bounded_succ_instance 35 ▸ (en 35 Φ).1 ξ gp.1 implies_conjunction_of_properties)).2.2.1 _ (count_in_set s _ _) d3 d2).imp fun _ q =>
    ⟨mv_poly_height_bound_mono q.1 ((s.bounded_succ_instance 36).ge.trans (s.up.trans_eq h_shift_result)), q.2⟩, d3, D4_vec_mul_injective⟩

end fast_growing_bounds_algebraic.C.submodule_join_and_sequence
