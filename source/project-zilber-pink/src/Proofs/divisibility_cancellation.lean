import Proofs.frobenius_valuation_filtration
set_option autoImplicit false
set_option pp.maxSteps 40
noncomputable section
namespace almost_complex_lattice_automorphic.valuation_frobenius_approximation.general_block_matrix
open Matrix MvPowerSeries almost_complex_lattice_automorphic.arithmetic_galois_representation_data almost_complex_lattice_automorphic.arithmetic_galois_representation_data.structure_equiv_lift almost_complex_lattice_automorphic.derivations_valuations_frobenius
variable {T : structure_equiv_lift} {m : T.main_structure_graded_algebra_evaluation_complex} {V : ValuationSubring ℂ} {p : ℕ} {x : T.X} {I : separating_model_data m} {τ : root_system_parameters T}

theorem mvps_divisibility_cancellation {σ : Type} {A A' B B' U U' Z Z' : MvPowerSeries σ ℂ} (a : lifting_data_pade_approximation_main V A) (a' : lifting_data_pade_approximation_main V A') (b : lifting_data_pade_approximation_main V B) (b' : lifting_data_pade_approximation_main V B')
    (u : lifting_data_pade_approximation_main V U) (u' : lifting_data_pade_approximation_main V U') (z : lifting_data_pade_approximation_main V Z) (z' : lifting_data_pade_approximation_main V Z') (h1 : theta_function_properties_trace_identities_and_valuation_bounds V (A * B - U)) (h2 : theta_function_properties_trace_identities_and_valuation_bounds V (A' * B' - U'))
    (h3 : theta_function_properties_trace_identities_and_valuation_bounds V (U * B' * Z - U' * B * Z')) (h4 : ¬ theta_function_properties_trace_identities_and_valuation_bounds V (B * B')) : theta_function_properties_trace_identities_and_valuation_bounds V (A * Z - A' * Z') := by
  have li : ∀ {F : MvPowerSeries σ ℂ}, lifting_data_pade_approximation_main V F → ∃ G, MvPowerSeries.map V.subtype G = F := fun h => ⟨fun a => ⟨_, h a⟩, rfl⟩
  have submatrix_2 : ∀ G : MvPowerSeries σ V, theta_function_properties_trace_identities_and_valuation_bounds V (MvPowerSeries.map V.subtype G) ↔ MvPowerSeries.map (IsLocalRing.residue V) G = 0 :=
    fun G => (forall_congr' fun a => ((IsLocalRing.residue_eq_zero_iff _).trans (V.valuation_lt_one_iff _)).symm).trans
      MvPowerSeries.ext_iff.symm
  obtain ⟨⟨A, rfl⟩, ⟨A', rfl⟩, ⟨B, rfl⟩, ⟨B', rfl⟩, ⟨U, rfl⟩, ⟨U', rfl⟩, ⟨Z, rfl⟩, Z', rfl⟩ :=
    And.intro (li a) (And.intro (li a') (And.intro (li b) (And.intro (li b') (And.intro (li u) (And.intro (li u')
      (And.intro (li z) (li z')))))))
  simp only [← map_mul, ← map_sub, submatrix_2] at h1 h2 h3 h4 ⊢
  simp only [map_mul, map_sub] at h1 h2 h3 h4 ⊢
  refine (mul_eq_zero.1 ?_).resolve_left h4
  linear_combination MvPowerSeries.map (IsLocalRing.residue V) B' * MvPowerSeries.map (IsLocalRing.residue V) Z * h1 -
    MvPowerSeries.map (IsLocalRing.residue V) B * MvPowerSeries.map (IsLocalRing.residue V) Z' * h2 + h3
theorem product_ratio_from_injectivity_and_comparison (inj : good_point_characterization_derivations_valuations_frobenius) (cmp : composition_compatibility) : product_ratio_condition := by
  intro T m _ V p κ _ _ _ r _ G _ R _ x s δ Φ φ F h t I τ c submonoid_element_is_nonsingular
  have nat_log_eval := (inj T m V p G _).2 I τ c
  have key : ∀ L : List (Fin T.n), ∃ s' Φ', rho_structure s' (L.map δ).prod Φ' ∧ s' • (L.map δ).prod • t • x = t • x ∧
      ultraproduct_valuation_hierarchy Φ' r r (L.map φ).prod τ := fun L => by
    induction L with
    | nil => exact ⟨1, AlgEquiv.refl, fun y f => by simp, by simp, fun a => ⟨(nat_log_eval a).1, fun u b e => (nat_log_eval (a * b - u)).2.2
        ((R.1 _).1 (by rw [map_sub, map_mul]; exact sub_eq_zero.2 e))⟩⟩
    | cons j L ih =>
      obtain ⟨s', Φ', h1, h2, h3⟩ := ih
      have fx : s j • δ j • t • x = t • x := by rw [T.mapped_G_satisfies_condition, smul_comm, (F.fix.2 j).1]
      have e : ∀ y : T.X, (s' * s j) • ((j :: L).map δ).prod • y = s' • (L.map δ).prod • s j • δ j • y := fun y => by
        rw [List.map_cons, List.prod_cons, (Commute.list_prod_right _ _ (List.forall_mem_map.2 fun i _ => (F.fix.2 i).2 j)).eq,
          mul_smul, mul_smul, T.mapped_G_satisfies_condition]
      exact ⟨s' * s j, Φ'.trans (Φ j), fun y f => by rw [e]; exact ((F.pf j).pb y _).trans (h1 _ f), by rw [e, fx, h2],
        cmp T m m V p κ κ r r G G R R m κ r (s j) (δ j) (Φ j) (φ j) _ I τ Φ' _ I τ (F.pf j).pb c
          ((F.pf j).reg 1 (one_mem _) 1 (one_mem _) _ _ I τ (by rw [one_mul, mul_one]; exact (F.pf j).pb) c
            (by rw [one_mul, mul_one, fx]; exact c.1)) (fx.symm ▸ c) h3⟩
  obtain ⟨s', Φ', h1, h2, h3⟩ := key (List.finRange T.n)
  rw [← List.ofFn_eq_map] at h1 h2 h3
  generalize (List.ofFn φ).prod = ψ at h h3
  have fr : ∀ a : κ, ∃ u b, r b ≠ 0 ∧ a * r b = r u := fun a => by
    obtain ⟨u, b, rfl⟩ := R.2 a
    by_cases z : r b = 0
    · exact ⟨0, 1, by simp, by simp [z]⟩
    · exact ⟨u, b, z, div_mul_cancel₀ _ z⟩
  refine ⟨s', Φ', ⟨c, submonoid_element_is_nonsingular⟩, ⟨h1, h2⟩, fun i => ⟨(h3 (one_point_measure_def m V i)).1, fun j => ?_⟩⟩
  obtain ⟨u, b, index_three, e⟩ := fr (ψ (r (one_point_measure_def m V i)))
  obtain ⟨u', b', h_eq2, e'⟩ := fr (ψ (r (one_point_measure_def m V j)))
  have id : ψ (r (one_point_measure_def m V i)) * r (one_point_measure_def m V j) ^ p = r (one_point_measure_def m V i) ^ p * ψ (r (one_point_measure_def m V j)) := by
    by_cases z : r (one_point_measure_def m V j) = 0
    · rw [z, map_zero, zero_pow G.1.ne_zero, mul_zero, mul_zero]
    · rw [← div_eq_div_iff ((map_ne_zero ψ).2 z) (pow_ne_zero p z), ← map_div₀, h, div_pow]
  have matrix_right_inverse := (h3 _).2 _ _ e
  have matrix_left_inverse := (h3 _).2 _ _ e'
  have unit_shift_lemma : theta_function_properties_trace_identities_and_valuation_bounds V (τ (u.1 * b'.1 * m.z j ^ p - u'.1 * b.1 * m.z i ^ p)) :=
    (nat_log_eval (u * b' * one_point_measure_def m V j ^ p - u' * b * one_point_measure_def m V i ^ p)).2.2 ((R.1 _).1 (by
      simp only [map_sub, map_mul, map_pow, ← e, ← e']; linear_combination r b * r b' * id))
  have pair_four_eq_neg_2 : ¬ theta_function_properties_trace_identities_and_valuation_bounds V (τ (b.1 * b'.1)) := fun z => mul_ne_zero index_three h_eq2 ((map_mul r b b').symm.trans ((R.1 _).2 ((nat_log_eval (b * b')).2.1 z)))
  simp only [map_sub, map_mul] at matrix_right_inverse matrix_left_inverse unit_shift_lemma pair_four_eq_neg_2 ⊢
  exact mvps_divisibility_cancellation (h3 (one_point_measure_def m V i)).1 (h3 (one_point_measure_def m V j)).1 (nat_log_eval b).1 (nat_log_eval b').1 (nat_log_eval u).1 (nat_log_eval u').1 (nat_log_eval (one_point_measure_def m V j ^ p)).1 (nat_log_eval (one_point_measure_def m V i ^ p)).1 matrix_right_inverse matrix_left_inverse unit_shift_lemma pair_four_eq_neg_2

end almost_complex_lattice_automorphic.valuation_frobenius_approximation.general_block_matrix
