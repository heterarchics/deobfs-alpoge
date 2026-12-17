import Proofs.constructible_curve_infimum
import Proofs.diophantine_transfer_bounds_2
import Proofs.ackermann_iterate_monotone

set_option autoImplicit false
noncomputable section
namespace fast_growing_bounds_algebraic.F.iterated_tower_bounds
open almost_complex_lattice_automorphic almost_complex_lattice_automorphic.data_bundle_almost_complex_lattice_automorphic
variable {a b k t x κ : ℕ}

theorem iterate_extensive (k x : ℕ) : x ≤ iterated_power_tower_bounded_height_finiteness k x := k.rec le_rfl fun _ h => h.trans Nat.lt_two_pow_self.le
theorem map_additivity_witt_vector_filtration_construction (j k x : ℕ) : iterated_power_tower_bounded_height_finiteness (j + k) x = iterated_power_tower_bounded_height_finiteness k (iterated_power_tower_bounded_height_finiteness j x) := k.rec rfl fun _ h => congrArg (2 ^ ·) h
theorem monotone_in_second_arg_approximation_data_main (k : ℕ) (l : a ≤ b) : iterated_power_tower_bounded_height_finiteness k a ≤ iterated_power_tower_bounded_height_finiteness k b := k.rec l fun _ => Nat.pow_le_pow_right two_pos
theorem iterated_bound_succ (l : k ≤ t) (h : a ≤ b) : iterated_power_tower_bounded_height_finiteness k a ≤ iterated_power_tower_bounded_height_finiteness t b := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le l
  exact (monotone_in_second_arg_approximation_data_main k h).trans ((iterate_extensive j _).trans_eq (map_additivity_witt_vector_filtration_construction ..).symm)
theorem pow_le_pow_bound (h : 4 ≤ t) (l : k ≤ t) : t ^ k ≤ iterated_power_tower_bounded_height_finiteness 2 t := by
  refine (Nat.pow_le_pow_left Nat.lt_two_pow_self.le k).trans ((pow_mul ..).ge.trans
    (Nat.pow_le_pow_right two_pos ((Nat.mul_le_mul_left _ l).trans ?_)))
  clear l
  change _ ≤ 2 ^ t
  induction t, h using Nat.le_induction with
  | base => decide
  | succ t u v => rw [pow_succ]; nlinarith
theorem rational_num_bound (n δ e : ℕ) (h : 16 ≤ b) (l : 8 * b ≤ κ) (l' : a < κ) :
    (a + 1) * (iterated_power_tower_bounded_height_finiteness 3 b * (taylor_determinant n b (a * δ + 1) (16 * b * e) + 1)) ^ 8 ≤ saturation_set n κ δ e := by
  unfold taylor_determinant saturation_set
  have u : a * δ + 1 + 16 * b * e + b ≤ (δ + e + κ) ^ 3 := by
    have := Nat.mul_le_mul_right δ l'.le
    have := Nat.mul_le_mul_right e l
    have : 2 * (δ + e + κ) ^ 2 ≤ (δ + e + κ) ^ 3 := by rw [pow_succ' _ 2]; exact Nat.mul_le_mul_right _ (by omega)
    nlinarith
  have k : κ ≤ δ + e + κ := le_add_self
  generalize δ + e + κ = x at *
  have v := (iterated_bound_succ (le_refl (n ^ 2 + 60)) (u.trans (pow_le_pow_bound (by omega) (by omega)))).trans_eq (map_additivity_witt_vector_filtration_construction ..).symm
  have w : iterated_power_tower_bounded_height_finiteness 3 b ≤ iterated_power_tower_bounded_height_finiteness (2 + (n ^ 2 + 60)) x := iterated_bound_succ (by omega) (by omega)
  have z := iterate_extensive (2 + (n ^ 2 + 60)) x
  refine le_trans ?_ (((pow_le_pow_bound (k := 25) (by omega) (by omega)).trans_eq (map_additivity_witt_vector_filtration_construction (2 + (n ^ 2 + 60)) 2 x).symm).trans (iterated_bound_succ (by omega) le_rfl))
  generalize iterated_power_tower_bounded_height_finiteness (2 + (n ^ 2 + 60)) x = y at *
  exact (Nat.mul_le_mul (by omega : _ ≤ y) (Nat.pow_le_pow_left (Nat.mul_le_mul w ((Nat.succ_le_succ v).trans
    (by nlinarith : y + 1 ≤ y * y))) 8)).trans_eq (by ring)
variable {n r M : ℕ} {L : structure_alt_jac n} {J : Fin n → ℝ} {θ : Fin r → period_domain_seminorm_axiom_bundle L J → ℂ} {ζ : ℂ}
theorem monotone_iterated_tower_bounds_2 (h : presentation_data_descent_data_frobenius_lifting L J θ M a ζ) (l : a ≤ b) : presentation_data_descent_data_frobenius_lifting L J θ M b ζ :=
  have s : ∀ {σ} {P : MvPolynomial σ ℤ}, spectral_gap_data a P → spectral_gap_data b P := fun u => ⟨u.1.trans l, fun m => (u.2 m).trans (Nat.cast_le.2 l)⟩
  ⟨h.card.trans l, h.form.imp fun _ u => ⟨u.1, u.2.1.trans l, u.2.2⟩, h.ne, h.sep, h.alg.imp fun _ u => ⟨u.1, s u.2.1, u.2.2⟩,
    h.eqn.imp fun _ u => u.imp fun _ u => ⟨fun P m => s (u.1 P m), u.2⟩⟩
theorem monotone_iterated_tower_bounds_3 {C} (h : height_bounded_by L J θ M ζ C a) (p : 0 < a) (l : a ≤ b) : height_bounded_by L J θ M ζ C b := fun Γ u v V w =>
  ⟨(h Γ u v V w).1, fun δ d e K e0 k z c => let ⟨a1, a2, a3⟩ := (h Γ u v V w).2 δ d e K e0 k z c
    ⟨a1, a2, fun W o => ⟨(a3 W o).1, (a3 W o).2.imp fun _ s => ⟨s.1, s.2.imp fun _ q => ⟨fun x m i => (q.1 x m i).trans (by
      rw [← Nat.cast_mul]
      rcases (C δ 1 * d).eq_zero_or_pos with y | y
      · rw [y, Nat.cast_zero, zero_pow p.ne']; positivity
      · exact pow_le_pow_right₀ (Nat.one_le_cast.2 y) l), q.2⟩⟩⟩⟩⟩
theorem fin (sp : spec_condition_for_adjoined) (fr : reduction_exists) {S : zeta_measure_structure} {D : data_bundle_almost_complex_lattice_automorphic} {θ : Fin r → period_domain_seminorm_axiom_bundle D.L D.y₀ → ℂ} (M0 : 0 < M) (block_matrix_type : 3 ∣ M)
    (z : (S.C D).ζ M ∈ IntermediateField.adjoin ℚ {ζ}) (monomial_to_poly : presentation_data_descent_data_frobenius_lifting D.L D.y₀ θ M t ζ) (w : structure_equiv_lift D ((S.C D).θ M) θ ζ a)
    (d : quaternion_structure D M ((S.C D).θ M) b (taylor_determinant D.n b)) (c : subalgebra_existence_property D M ((S.C D).θ M) b) (h : 16 ≤ b) (q : (S.C D).r M ≤ b) (l : 8 * b ≤ κ)
    (l' : a < κ) : height_bounded_by D.L D.y₀ θ M ζ (saturation_set D.n κ) κ := by
  refine monotone_iterated_tower_bounds_3 (transfer_of_bound_across_maps w (fr D M _ _ _ M0 block_matrix_type ((S.C D).base M M0 block_matrix_type).1 ζ b _ ?_ (sp S D M M0 block_matrix_type ζ z) d c h
    ((Fintype.card_fin _).trans_le q)) fun δ e => rational_num_bound _ δ e h l l') (by omega) l
  obtain ⟨P, p0, -, p⟩ := monomial_to_poly.alg
  by_contra k
  exact p0 (algebraicIndependent_iff.1 (algebraicIndependent_unique_type_iff.2
    fun a => k ((IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).1 a)) P p)

theorem holds_iterated_tower_bounds_2 : main_proposition_implication_chain_fast_growing_bounds_algebraic := fun sp fr cast_to_complex product_height ⟨S, h⟩ downward_map n L J M _ m _ M0 block_matrix_type _ => by
  obtain ⟨D, rfl, e, e'⟩ : ∃ D : data_bundle_almost_complex_lattice_automorphic, D.n = n ∧ D.L ≍ L ∧ D.y₀ ≍ J := ⟨⟨n, L, J, m⟩, rfl, .rfl, .rfl⟩
  subst e e'
  obtain ⟨B, z⟩ := (S.C D).base M M0 block_matrix_type
  have s₀ := sp S D M M0 block_matrix_type _ (IntermediateField.mem_adjoin_simple_self ℚ _)
  obtain ⟨R, r, a, θ, ζ, z', monomial_to_poly, t⟩ := product_height D M _ _ _ M0 block_matrix_type B (s₀.sub _ s₀.top).2 _ z
  obtain ⟨b₀, c⟩ := cast_to_complex S h D M M0 block_matrix_type
  obtain ⟨b₁, d⟩ := downward_map D (S.C D) M M0 block_matrix_type
  obtain ⟨b, hb⟩ : ∃ b, 16 + b₀ + b₁ + R + a + (S.C D).r M ≤ b := ⟨_, le_rfl⟩
  exact ⟨8 * b, r, θ, ζ, monotone_iterated_tower_bounds_2 monomial_to_poly (by omega), fin sp fr M0 block_matrix_type z' monomial_to_poly t (d b (by omega)) (c b (by omega)) (by omega) (by omega)
    le_rfl (by omega)⟩

theorem iterate_f_bound {F : ℕ → ℕ} (g : fast_growing_structure F) (h : ∀ R, growth_param_conditions R → F R ≤ ack 18 R) (s : ℕ) : 8 * F (F (s + 65536)) ≤ entropy_bound_function s := by
  have b : growth_param_conditions (s + 65536) := le_add_self
  have bound_iterated : growth_param_conditions (F (s + 65536)) := b.trans (fast_growing_bounds_algebraic.J.infl_le_one_step g _)
  have u : s + 65536 ≤ ack 20 (s + 5) := by
    have := fast_growing_bounds_algebraic.J.power_99_le_ack_succ (m := 19) (i := 3) (by decide) (by decide) (s + 4)
    have := lt_ack_right (19 + 1) (s + 4)
    rw [ack_succ_succ]
    refine le_trans ?_ (ack_mono_left _ (show 2 ≤ 19 by decide))
    simp only [ack_two]
    omega
  have k : ∀ {x y}, x ≤ ack 20 y → ack 18 x ≤ ack 20 (y + 1) := fun l =>
    (ack_le_ack (by decide) l).trans_eq (ack_succ_succ 19 _).symm
  exact (gl_scaling_invariance.filter_mul_step (j := 0) (bound_iterated.trans (fast_growing_bounds_algebraic.J.infl_le_one_step g _)) (le_trans (by decide) (bound_iterated.trans (fast_growing_bounds_algebraic.J.infl_le_one_step g _))) le_rfl).trans
    ((ack_mono_left _ (show 6 ≤ 18 by decide)).trans ((k ((h _ bound_iterated).trans (k ((h _ b).trans (k u))))).trans (fast_growing_bounds_algebraic.J.abs_bound 20 (by omega))))
theorem rational_vector_in_submodule : iterated_bound_conclusion := fun sp fr mv F ok weight_div_mul_left => by
  suffices h : holds_free_lattice_evaluation fun {n} L J M s => ∃ (r : ℕ) (θ : Fin r → period_domain_seminorm_axiom_bundle L J → ℂ), ∃ ζ, presentation_data_descent_data_frobenius_lifting L J θ M (entropy_bound_function s) ζ ∧
      height_bounded_by L J θ M ζ (saturation_set n (entropy_bound_function (entropy_bound_function s))) (entropy_bound_function (entropy_bound_function s)) from
    ⟨h, fun n L J M s a b c d e => let ⟨r, θ, ζ, u, _⟩ := h n L J M s a b c d e; ⟨r, θ, ζ, u⟩⟩
  intro n L J M s m submatrix_2 M0 block_matrix_type l
  have g := ok.to_onnf_abbrev.1.tofast_growing_structure
  have b : growth_param_conditions (s + 65536) := le_add_self
  have r := fast_growing_bounds_algebraic.J.infl_le_one_step g
  have subspace_rank_closure : ∀ {x}, s ≤ x → choice_admissibility L x := fun o => ⟨submatrix_2.1.trans o, fun a j k => (submatrix_2.2 a j k).trans (Int.ofNat_le.2 o)⟩
  obtain ⟨J', delta_x_expansion_sum, delta_eq_difference⟩ := ok.y0_in_domain_X n L _ b (subspace_rank_closure le_self_add) J m
  obtain ⟨D, rfl, e, e'⟩ : ∃ D : data_bundle_almost_complex_lattice_automorphic, D.n = n ∧ D.L ≍ L ∧ D.y₀ ≍ J' := ⟨⟨n, L, J', connectedComponentIn_subset _ _ delta_x_expansion_sum⟩, rfl, .rfl, .rfl⟩
  subst e e'
  have sd : bounded_integral_element_bounded_integrality D (F (s + 65536)) := ⟨b.trans (r _), subspace_rank_closure (le_self_add.trans (r _)), delta_eq_difference⟩
  have l : OpSubgroupStructure M (F (s + 65536)) := ⟨M0, block_matrix_type, l.trans (le_self_add.trans (r _))⟩
  obtain ⟨S, N, implies_E⟩ := universal_constructible_structure_exists ok.product_height
  obtain ⟨a, a1, q, θ, ζ, z, monomial_to_poly, t⟩ := weight_div_mul_left D _ M _ sd (implies_E D) l
  have k := iterate_f_bound g ok.to_onnf_abbrev.2 s
  have k' := s_leq_bound_function (entropy_bound_function s)
  have b' : 65536 ≤ F (F (s + 65536)) := sd.1.trans (r _)
  obtain ⟨θ', u⟩ := (mv _ _ J m _ delta_x_expansion_sum).2 M (entropy_bound_function s) q θ ζ _ _ (monotone_iterated_tower_bounds_2 monomial_to_poly (by omega)) (fin sp fr M0 block_matrix_type z monomial_to_poly t (ok.exists_decomposition D _ M _ sd (implies_E D) l)
    (ok.cast_to_complex D _ M _ sd (implies_E D) l) (by omega) ((N.nm D M _ sd l).r.trans (ok.to_onnf_abbrev.1.f_i_nonzero _)) (k.trans k') (by omega))
  exact ⟨q, θ', ζ, u⟩

end fast_growing_bounds_algebraic.F.iterated_tower_bounds
