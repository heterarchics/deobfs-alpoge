import Proofs.langlands_determinant_bounds
import Proofs.integer_matrix_span_bounds

set_option autoImplicit false
set_option linter.all false
set_option maxSynthPendingDepth 3
noncomputable section
namespace almost_complex_lattice_automorphic.valuation_frobenius_approximation.dense_approximation_module_transfer
open Matrix almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.arithmetic_galois_representation_data almost_complex_lattice_automorphic.arithmetic_galois_representation_data.structure_equiv_lift
open almost_complex_lattice_automorphic.valuation_frobenius_approximation.Q (set_closed_under_mul_representation_galois_scaled_hom)
open almost_complex_lattice_automorphic.LT.A (B)
open almost_complex_lattice_automorphic.transfer_structure_congruence (algebraic_structure_data_centralizer_adjoin_approximation map_int_to_rat embedding_mul_vec spectral_sl2_analytic)
open almost_complex_lattice_automorphic.matrix_degree_bounded (good_submodule_condition le_pow_base_bound)
open almost_complex_lattice_automorphic.Top.special_element_embedding (mulvec_injective_trivial_kernel)
variable {Φ : ℕ → ℕ} {S : zeta_measure_structure}
theorem span_bilinear_closure {n : ℕ} {L : structure_alt_jac n} {s t : Set (vec_2 n ℚ)} {V : nat_le_mul_class n} (h : ∀ x ∈ s, ∀ y ∈ t, ad L ℚ x *ᵥ y ∈ V) {x y} (a : x ∈ Submodule.span ℚ s)
    (b : y ∈ Submodule.span ℚ t) : ad L ℚ x *ᵥ y ∈ V :=
  (Submodule.span_le (p := V.comap (ad L ℚ x).mulVecLin)).2 (fun y b => Set.mem_of_eq_of_mem (s := V) (ad_antisymmetric_simultaneous_diagonalization_lie (L := L) x y) (V.neg_mem
    ((Submodule.span_le (p := V.comap (ad L ℚ y).mulVecLin)).2 (fun x c => Set.mem_of_eq_of_mem (s := V) (ad_antisymmetric_simultaneous_diagonalization_lie (L := L) y x)
      (V.neg_mem (h x c y b))) a))) b
theorem module_property_transfer (g : fast_growing_bounds_algebraic.fast_growing_structure Φ) (sp : transfer_structure_congruence.step_2_commutator_property) (term_soudpy : fast_growing_bounds_algebraic.M.schwarz_vanishing_approximation Φ) (sub : fast_growing_bounds_algebraic.M.universal_U_decomposition Φ) : fast_growing_bounds_algebraic.M.adjoin_closure_property (fast_growing_bounds_algebraic.iterate_99 Φ) := fun D c 𝔱 R f_preserves_bound => by
  have ch := g.prod_pow_units f_preserves_bound.1.1
  have nR : D.n ≤ R := f_preserves_bound.1.2.1.1
  obtain ⟨W₀, G, w⟩ : ∃ W₀, good_function_structure_probabilistic_independence_bounds c 𝔱 W₀ ∧ ∀ W, good_function_structure_probabilistic_independence_bounds c 𝔱 W → W₀ ≤ W := ⟨sInf {W | good_function_structure_probabilistic_independence_bounds c 𝔱 W}, ⟨fun x u y v => Submodule.mem_sInf.2 fun W k =>
    k.1 x (Submodule.mem_sInf.1 u W k) y (Submodule.mem_sInf.1 v W k), fun a u => Submodule.mem_sInf.2 fun W k => k.2.1 a u,
      fun U h x r u v => Submodule.mem_sInf.2 fun W k => k.2.2 U h x r u v⟩, fun W k => sInf_le k⟩
  let V (b : ℕ) : nat_le_mul_class D.n := .span ℚ (cast_vec_int_to_rat '' {a | a ∈ W₀ ∧ ∀ i, |a i| ≤ b})
  have monomial_to_poly : Monotone V := fun a b l => Submodule.span_mono (Set.image_mono fun x h => ⟨h.1, fun i => (h.2 i).trans (Int.ofNat_le.2 l)⟩)
  have commutator_x : ∀ b : ℕ, R ≤ b → ∀ x y : vec_2 D.n ℤ, (∀ i, |x i| ≤ b) → (∀ i, |y i| ≤ b) → ad D.L ℤ x *ᵥ y ∈ W₀ → ad D.L ℚ (cast_vec_int_to_rat x) *ᵥ cast_vec_int_to_rat y ∈ V (b ^ 5) :=
    fun b l x y p q m => Submodule.subset_span ⟨_, ⟨m, fast_growing_bounds_algebraic.M.bounded_matrix_vector_product_bound (c := fun k => (D.L.c k).map Int.cast) (nR.trans l)
      (fun i j k => (f_preserves_bound.1.2.1.2 i j k).trans (Int.ofNat_le.2 l)) p q⟩, map_adjugate_mul_vec x y⟩
  obtain ⟨k, l, st⟩ := fast_growing_bounds_algebraic.M.lift_matrix_invariance (fun k => V (Φ (Φ R) ^ 5 ^ k)) fun a b l =>
    monomial_to_poly (Nat.pow_le_pow_right (by omega) (Nat.pow_le_pow_right (by norm_num) l))
  have matrix_right_inverse := g.pow R (a := 5) (c := k)
  have matrix_left_inverse := g.pow (Φ (Φ R)) (a := Φ (Φ R)) (c := 5 ^ k)
  have unit_shift_lemma := Nat.le_self_pow (pow_pos (show 0 < 5 by norm_num) k).ne' (Φ (Φ R))
  simp only [pow_succ 5, pow_mul] at st
  generalize Φ (Φ R) ^ 5 ^ k = b at st matrix_left_inverse unit_shift_lemma
  obtain ⟨e, i_e_anticommutation⟩ := galois_descent_framework.adjoint_action_invariant_subspace.ex D
  have q : ∀ x : vec_2 D.n ℚ, e *ᵥ int_to_rat_coe x = 0 ↔ ∀ y ∈ D.X, spectral_sl2_analytic D y x := fun x =>
    ⟨fun h y m => by have := (i_e_anticommutation.2 (int_to_rat_coe x)).2 y m; rwa [h, sub_zero] at this,
      fun h => galois_descent_framework.adjoint_action_invariant_subspace.val i_e_anticommutation (zero_mem _) fun y m => by rw [sub_zero]; exact h y m⟩
  obtain ⟨W, hW⟩ : ∃ W : Submodule ℤ (vec_2 D.n ℤ), ∀ a, a ∈ W ↔ cast_vec_int_to_rat a ∈ V b :=
    ⟨((V b).restrictScalars ℤ).comap ((Algebra.linearMap ℤ ℚ).compLeft (Fin D.n)), fun _ => Iff.rfl⟩
  have scalar_mul_preserves_valuation := (fast_growing_bounds_algebraic.K.holds_free_lattice_evaluation.property_implies_bounded_rational_solution_existence (Fin D.n) (Φ R) (Set.range fun i j => (e i j : ℂ)) (ch.1.trans ch.2.1) ((Fintype.card_fin _).trans_le (by omega)) (by
    rintro _ ⟨i, rfl⟩ j; exact (term_soudpy D R e f_preserves_bound.1 i_e_anticommutation).1 i j.1)).1
  have t : good_function_structure_probabilistic_independence_bounds c 𝔱 W := by
    refine ⟨fun x u y v => ?_, fun a h => ?_, fun U h x r u v => ?_⟩ <;> rw [hW]
    · rw [map_adjugate_mul_vec]
      refine span_bilinear_closure ?_ ((hW x).1 u) ((hW y).1 v)
      rintro _ ⟨x, p, rfl⟩ _ ⟨y, q, rfl⟩
      exact st (commutator_x b (by omega) x y p.2 q.2 (G.1 x p.1 y q.1))
    · refine (AddSubgroup.closure_le (V b).toAddSubgroup).2 ?_ (scalar_mul_preserves_valuation (cast_vec_int_to_rat a) ((fast_growing_bounds_algebraic.M.real_matrix_null_vector_iff_complex e _).2 ((q _).2 h)) fun i => Rat.den_intCast _)
      rintro x ⟨p, r⟩
      obtain ⟨x, rfl⟩ : ∃ y, x = cast_vec_int_to_rat y := ⟨fun i => (x i).num, funext fun i => (Rat.coe_int_num_of_den_eq_one (r i).1).symm⟩
      refine monomial_to_poly ((g.A_j_le_F (j := 1)).trans unit_shift_lemma) (Submodule.subset_span ⟨x, ⟨G.2.1 x ((q _).1 ((fast_growing_bounds_algebraic.M.real_matrix_null_vector_iff_complex e _).1 p)), fun i => ?_⟩, rfl⟩)
      exact_mod_cast (show |(x i : ℚ)| ≤ fast_growing_bounds_algebraic.A 1 (Φ R) from (r i).2)
    obtain ⟨D₁, h_analytic_decomp, φ, z, p_lifts_to_ring, -, s, -⟩ := sub D c 𝔱 R f_preserves_bound U r
    obtain ⟨x, rfl⟩ := (p_lifts_to_ring.p_lifts_to_ring.2.2 x).1 v
    rw [map_adjugate_mul_vec]
    refine span_bilinear_closure ?_ (f_preserves_bound.2.2.2 u) (fast_growing_bounds_algebraic.M.integer_matrix_vector_in_span_of_columns φ x)
    rintro _ ⟨m, a, rfl, p⟩ _ ⟨j, rfl⟩
    refine monomial_to_poly ((g.pow (Φ R) (a := Φ R) (c := 5)).trans unit_shift_lemma) (commutator_x (Φ R) ch.2.1 a (φ *ᵥ Pi.single j 1) (fun i => (p i).trans (Int.ofNat_le.2 ch.2.1))
      (fun i => ?_) (G.2.2 U a _ r m ((p_lifts_to_ring.p_lifts_to_ring.2.2 _).2 ⟨_, rfl⟩)))
    rw [mulVec_single_one]
    exact ((fast_growing_bounds_algebraic.K.holds_free_lattice_evaluation.bounded_complex_number_property_holds_root_norm_and_integrality _ _ (fast_growing_bounds_algebraic.M.prop_implies_succ (s i j))).2.2.2.2.2.2 _ rfl).2
  obtain ⟨d, d0, combined_gauge_map⟩ := gen sp f_preserves_bound.2.1
  let E : Matrix {a : vec_2 D.n ℤ // a ∈ W₀ ∧ ∀ i, |a i| ≤ b} (Fin D.n) ℤ := of fun a => a.1
  obtain ⟨r, l, f, k, z, u⟩ := fast_growing_bounds_algebraic.hermite_polynomial_family.next_lead_determinant (fast_growing_bounds_algebraic.hermite_polynomial_family.matrix_rank_bound_by_cols (Fintype.card_fin D.n).le E)
  refine ⟨_, (fast_growing_bounds_algebraic.M.determinant_bound_for_integer_matrix g (R := Φ (Φ (Φ R))) (show 65536 ≤ _ by omega) (by omega) (E := E.submatrix f k) fun i j =>
    ((f i).2.2 _).trans (Int.ofNat_le.2 matrix_left_inverse)).trans (by omega), Int.natAbs_pos.2 z, fun W' m i => w W' m ((Submodule.span_le (p := W₀)).2
      (by rintro _ ⟨a, rfl⟩; exact a.2.1) (fast_growing_bounds_algebraic.M.int_valuation E f k (fun y h => funext fun j => ?_) i))⟩
  exact fast_growing_bounds_algebraic.M.ad_injective_via_dot_product d0 (s := {a | a ∈ W₀ ∧ ∀ i, |a i| ≤ b}) (fun a p => congrFun (u y h) ⟨a, p⟩) ((hW _).1 (combined_gauge_map _ t j))

end almost_complex_lattice_automorphic.valuation_frobenius_approximation.dense_approximation_module_transfer
