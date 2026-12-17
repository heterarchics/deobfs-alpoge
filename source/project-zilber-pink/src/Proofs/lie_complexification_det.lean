import Proofs.adjoin_semiconjugacy
import Proofs.intertwining_lattice_divisibility
import Proofs.algebraic_integer_discriminant

set_option autoImplicit false
noncomputable section
namespace fast_growing_bounds_algebraic.gl_scaling_invariance
open almost_complex_lattice_automorphic Matrix Module NumberField L valuation_integrality_spectral lie_adjugation_intertwining.R
open lie_adjugation_intertwining (unit_coefficient_in_valuation_ring)
open scoped IntermediateField
variable {D : data_bundle_almost_complex_lattice_automorphic} {ε : sq_matrix D.n ℂ} {R : ℕ} {z : ℂ}
theorem matrix_entry_bound_conjTranspose (a : vec_2 D.n ℂ) : a ∈ cons_bit ⊤ := lie_algebra_galois_descent.2 fun _ => trivial
theorem L_in_top_set (D : data_bundle_almost_complex_lattice_automorphic) : bounded_sum_inductive D.L (cons_bit ⊤) := ⟨fun _ _ _ _ => matrix_entry_bound_conjTranspose _, fun x h a _ => by
  rw [fixed_subfield_def, ad_trace_bilinear_form, (ext_iff_mulVec.2 fun b => by rw [ad_antisymmetric_simultaneous_diagonalization_lie, zero_mulVec]; exact neg_eq_zero.2 (h b (matrix_entry_bound_conjTranspose b)) : almost_complex_lattice_automorphic.ad D.L ℂ x = 0), zero_mul,
    trace_zero], (separable_poly_implies_diagonalizable (bounded_lattice_approximation.trivial_submodule_point_properties (mem_connectedComponentIn D.mem)) bot_le).inv.imp fun _ h => ⟨h.1, fun _ _ => matrix_entry_bound_conjTranspose _, h.2.2⟩⟩
theorem epsilon_in_L_top_set (h : unit_coefficient_in_valuation_ring D ε) : idempotent_projection_properties D.L (cons_bit ⊤) ε := by
  have i : ∀ a b, ε *ᵥ b = b → ε *ᵥ commutator_x D.L a b = commutator_x D.L a b := fun a b u => by rw [commutator_x, mulVec_mulVec, h.2.1, ← mulVec_mulVec, u]
  refine ⟨h.1, adjoint_characterization.1 (weight_decomposition_proximity.padic_centralizer_bound.central_element_commutes_with h.2.1), fun z => h.2.2.prop.1 (by rw [z]; simp), fun _ => matrix_entry_bound_conjTranspose _, fun a _ => i a, fun W w x m u z b =>
    (h.2.2.le_of_le (y := W ⊓ LinearMap.range ε.mulVecLin) ⟨(Submodule.ne_bot_iff _).2 ⟨x, ⟨m, x, u⟩, z⟩, eq_top_iff.2 fun a _ =>
      B.mem_ad_stabilizer_iff.2 ?_⟩ inf_le_right ⟨b, rfl⟩).1⟩
  rintro _ ⟨v, c, rfl⟩
  have : ε *ᵥ ε *ᵥ c = ε *ᵥ c := by rw [mulVec_mulVec, h.1]
  exact ⟨w a (matrix_entry_bound_conjTranspose a) _ v this, _, i a _ this⟩
theorem epsilon_set_card_bound {s : Finset (sq_matrix D.n ℂ)} (h : ∀ ε, ε ∈ s ↔ unit_coefficient_in_valuation_ring D ε) : s.card ≤ D.n :=
  let ⟨_, a, b, _⟩ := (L_in_top_set D).c_vertex_element
  (Finset.card_le_card fun ε m => (b ε).2 (epsilon_in_L_top_set ((h ε).1 m))).trans a
theorem det_natAbs_is_algebraic_integer (h : unit_coefficient_in_valuation_ring D ε) : weight_decomposition_proximity.is_integer_matrix_shimura_heights_and_zariski_topology (transpose_relation D.L ℤ).det.natAbs ε := by
  simpa using weight_decomposition_proximity.pairing_with_nu_definition.divisibility_from_intertwining_data (q := 1) (q' := 1) (N := 1) (weight_decomposition_proximity.pairing_with_nu_definition.identity_intertwining (weight_decomposition_proximity.pairing_with_nu_definition.finSuccEquiv_degree_bounded (epsilon_in_L_top_set h) (L_in_top_set D))) (epsilon_in_L_top_set h) (L_in_top_set D)
    ⟨one_pos, fun a => ⟨a, trivial, fun x _ => by simp⟩⟩ (fun a b => by
      rw [ad_trace_bilinear_form, mul_assoc (almost_complex_lattice_automorphic.ad _ _ _), weight_decomposition_proximity.padic_centralizer_bound.central_element_scales_ad h.2.1 b, mul_assoc ε, ← h.2.1, ← mul_assoc ε, h.1]) (one_mul _).dvd
theorem det_natAbs_positive (D : data_bundle_almost_complex_lattice_automorphic) : 0 < (transpose_relation D.L ℤ).det.natAbs :=
  Int.natAbs_pos.2 fun z => M_nonsingular (R := ℚ) D.mem ((Int.cast_det (transpose_relation D.L ℤ)).symm.trans (by rw [z, Int.cast_zero]))
theorem det_natAbs_bound_lie_algebra_determinant_bounds_2 (h : ∀ i j k, (D.L.c i j k).natAbs ≤ R) :
    (transpose_relation D.L ℤ).det.natAbs ≤ D.n.factorial * (D.n * (D.n * (R * R))) ^ D.n := by
  have c : ∀ i j k, |D.L.c i j k| ≤ R := fun i j k => (Int.natCast_natAbs _).symm.trans_le (by exact_mod_cast h i j k)
  have s : ∀ (f : Fin D.n → ℤ) (x : ℕ), (∀ i, |f i| ≤ x) → |∑ i, f i| ≤ (D.n * x : ℕ) := fun f x p =>
    (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun i _ => p i).trans_eq (by simp))
  have := det_le (A := transpose_relation D.L ℤ) (abv := AbsoluteValue.abs) fun i j => s _ _ fun a => s _ (R * R) fun b =>
    (abs_mul _ _).trans_le ((mul_le_mul (c ..) (c ..) (abs_nonneg _) (by positivity)).trans_eq (by simp))
  rw [AbsoluteValue.abs_apply, ← Int.natCast_natAbs, Fintype.card_fin, nsmul_eq_mul] at this
  exact_mod_cast this
variable (h : ∃ P : Polynomial ℤ, P ≠ 0 ∧ P.natDegree ≤ R ∧ (∀ i, |P.coeff i| ≤ R) ∧ Polynomial.aeval z P = 0)
include h
theorem exists_nonzero_integer_solution : ∃ m : ℤ, ∃ c ≤ R * (R + 1), m ≠ 0 ∧ W.bounded_integral_element_conjecture_hypothesis_coercions c (m * z) := by
  obtain ⟨P, p0, -, pc, smul_zero_is_zero⟩ := h
  have b : ∀ σ : ℂ ≃+* ℂ, ‖σ z‖ ≤ R + 1 := fun σ => by
    have := Polynomial.IsRoot.norm_lt_cauchyBound (a := σ z) ((Polynomial.map_ne_zero_iff (f := algebraMap ℤ ℂ) Int.cast_injective).2 p0)
      ((Polynomial.eval_map_algebraMap P _).trans ((Polynomial.aeval_algHom_apply σ.toRingHom.toIntAlgHom z P).trans (by rw [smul_zero_is_zero, map_zero])))
    exact_mod_cast this.le.trans (add_le_add_left (b := _) (c := (R : NNReal)) ((div_le_self zero_le (by
      rw [Polynomial.leadingCoeff_map_of_injective Int.cast_injective, ← NNReal.coe_le_coe]
      simpa [Int.norm_eq_abs] using Int.cast_le (R := ℝ).2 (Int.one_le_abs (Polynomial.leadingCoeff_ne_zero.2 p0)))).trans (Finset.sup_le fun i _ => by
        rw [Polynomial.coeff_map, ← NNReal.coe_le_coe]
        simpa [Int.norm_eq_abs] using Int.cast_le (R := ℝ).2 (pc i))) 1)
  refine ⟨P.leadingCoeff, _, le_rfl, Polynomial.leadingCoeff_ne_zero.2 p0, zsmul_eq_mul z _ ▸ isIntegral_leadingCoeff_smul P z smul_zero_is_zero, fun σ => ?_⟩
  rw [map_mul, map_intCast, norm_mul, Complex.norm_intCast]
  refine (mul_le_mul (b := (R : ℝ)) (by exact_mod_cast pc _) (b σ) (norm_nonneg _) (by positivity)).trans (le_trans ?_ (Real.add_one_le_exp _))
  push_cast
  linarith
theorem algebraic_element_properties (galois_discriminant_cond : galois_discriminant_condition) : IsAlgebraic ℚ z ∧ finrank ℚ ℚ⟮z⟯ ≤ R ∧
    ∃ r : ℕ, 0 < r ∧ ramification_controlled_set r (valuation_integrality_spectral.bounded_chart_structure ℚ⟮z⟯) ∧ Real.log r ≤ (2 * (R * (R * (R * (R + 1)) + R)) : ℕ) := by
  obtain ⟨m, c, cl, m0, hm⟩ := exists_nonzero_integer_solution h
  obtain ⟨P, p0, pd, -, smul_zero_is_zero⟩ := h
  have q0 := (Polynomial.map_ne_zero_iff (f := algebraMap ℤ ℚ) Int.cast_injective).2 p0
  have zeta_first_n_coords := (Polynomial.aeval_map_algebraMap ℚ z P).trans smul_zero_is_zero
  have a : IsAlgebraic ℚ z := ⟨_, q0, zeta_first_n_coords⟩
  have f := (IntermediateField.adjoin.finrank a.isIntegral).trans_le ((Polynomial.natDegree_le_of_dvd (minpoly.dvd ℚ z zeta_first_n_coords) q0).trans
    (Polynomial.natDegree_map_le.trans pd))
  have := IntermediateField.adjoin.finiteDimensional a.isIntegral
  have := IntermediateField.adjoin.finiteDimensional (K := ℚ) hm.1.tower_top
  have := B.product_sum_eval ℚ⟮m * z⟯
  have f' : (finrank ℚ ℚ⟮m * z⟯ : ℝ) ≤ R := by
    exact_mod_cast (IntermediateField.finrank_le_of_le_right (IntermediateField.adjoin_simple_le_iff.2
      (mul_mem (intCast_mem _ m) (IntermediateField.mem_adjoin_simple_self ℚ z)))).trans f
  refine ⟨a, f, _, Int.natAbs_pos.2 (discr_ne_zero ℚ⟮m * z⟯), fun q O σ p n v i => B.decomposition_group_antitone (IntermediateField.adjoin_simple_le_iff.2 ?_)
    ((galois_discriminant_cond _).2 q O σ p n v i), ?_⟩
  · simpa [m0] using mul_mem (inv_mem (intCast_mem ℚ⟮m * z⟯ m)) (IntermediateField.mem_adjoin_simple_self ℚ (m * z))
  rw [Nat.cast_natAbs, Int.cast_abs]
  refine (E.algebraic_integer_discriminant_bounds.discriminant_bound_from_bounded_set (E.algebraic_integer_discriminant_bounds.span_bounded_elements (G := {m * z}) c.cast_nonneg fun x u => Set.mem_singleton_iff.1 u ▸ hm)).trans ?_
  have : (c : ℝ) ≤ R * (R + 1) := by exact_mod_cast cl
  push_cast
  gcongr
end fast_growing_bounds_algebraic.gl_scaling_invariance
