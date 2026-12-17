module
public import Proofs.weighted_degree_components
public import Proofs.bounded_vector_construction

@[expose] public section

noncomputable section
namespace entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions
open MvPolynomial

abbrev const_fin_fun (d n : ℕ) : Fin d → ℕ := fun _ => n

variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (m : ℕ)

def option_elim_fun (v : Fin 3) (e : ℕ) : triplet_structure p (Fin 2) (main_hypotheses_bundle_automorphic_transfer_framework_2 K (const_fin_fun 3 (m + 1))) :=
  ![sig v e (teichm_ller_lift p (const_fin_fun 3 (m + 1)) K) 0, sig v e (teichm_ller_lift p (const_fin_fun 3 (m + 1)) K) 1]

def mu_applied_to_base : tree_node_tree_pullback_submodule (const_fin_fun 3 (m + 1)) := ⟨(1, 0), Nat.succ_pos m⟩

def support_restricted_submodule_graded_ideal_witt_constructions (s : ℝ) : Submodule K (main_hypotheses_bundle_automorphic_transfer_framework_2 K (const_fin_fun 3 (m + 1))) :=
  restrictSupport K {a | s ≤ (a (mu_applied_to_base m) : ℝ) / (p : ℝ) ^ m}

def derivative_constraint_submodule (v : Fin 3) (e : ℕ) (g : ℝ) : Submodule K (main_hypotheses_bundle_automorphic_transfer_framework_2 K (const_fin_fun 2 (m + 1))) :=
  ⨅ I : spanning_communicator_condition (const_fin_fun 2 (m + 1)), (support_restricted_submodule_graded_ideal_witt_constructions p K m (g - (e + m + 1) * degree_2 p 1 I)).comap
    ((ev K _ (option_elim_fun p K m v e)).toLinearMap ∘ₗ D p K I)

def expressible_by_small_circuit (r : ℕ) (l T s : ℝ) : Submodule K (main_hypotheses_bundle_automorphic_transfer_framework_2 K (const_fin_fun 2 (m + 1))) :=
  (⨅ i : Fin 2, weight_le_submodule_graded_ideal_witt_constructions_2 p _ K (coefficients_small_mod_p {i}) (T * (l + s))) ⊓
    ⨅ (v : Fin 3) (e : ℕ) (_ : 1 ≤ e) (_ : e ≤ r), derivative_constraint_submodule p K m v e (T * ((e - 1) * l - s * e))

def span_product_submodule (r : ℕ) (l T s δ : ℝ) : Submodule K (main_hypotheses_bundle_automorphic_transfer_framework_2 K (const_fin_fun 2 (m + 1))) :=
  Submodule.span K {x | ∃ P ∈ expressible_by_small_circuit p K m r l T s, ∃ A ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 δ, x = P * A}

variable {p K m} {r : ℕ} {l T T' s s' δ δ' : ℝ} {P P' : main_hypotheses_bundle_automorphic_transfer_framework_2 K (const_fin_fun 2 (m + 1))}

theorem membership_derivative_characterization {v : Fin 3} {e : ℕ} {g : ℝ} : P ∈ derivative_constraint_submodule p K m v e g ↔
    ∀ I, ev K _ (option_elim_fun p K m v e) (D p K I P) ∈ support_restricted_submodule_graded_ideal_witt_constructions p K m (g - (e + m + 1) * degree_2 p 1 I) := by
  simp only [derivative_constraint_submodule, Submodule.mem_iInf, Submodule.mem_comap, LinearMap.coe_comp,
    Function.comp_apply, AlgHom.toLinearMap_apply]

theorem membership_two_variable_characterization : P ∈ expressible_by_small_circuit p K m r l T s ↔ (∀ i : Fin 2, P ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K (coefficients_small_mod_p {i}) (T * (l + s))) ∧
    ∀ (v : Fin 3) (e : ℕ), 1 ≤ e → e ≤ r → P ∈ derivative_constraint_submodule p K m v e (T * ((e - 1) * l - s * e)) := by
  simp only [expressible_by_small_circuit, Submodule.mem_inf, Submodule.mem_iInf]

omit [Fact p.Prime] in
private theorem mem_iff_support_bound {Q : main_hypotheses_bundle_automorphic_transfer_framework_2 K (const_fin_fun 3 (m + 1))} :
    Q ∈ support_restricted_submodule_graded_ideal_witt_constructions p K m s ↔ ∀ a ∈ Q.support, s ≤ (a (mu_applied_to_base m) : ℝ) / (p : ℝ) ^ m := Iff.rfl

omit [Fact p.Prime] in
private theorem mem_monotone_decrease_graded_ideal_witt_constructions_2 {Q : main_hypotheses_bundle_automorphic_transfer_framework_2 K (const_fin_fun 3 (m + 1))} (h : Q ∈ support_restricted_submodule_graded_ideal_witt_constructions p K m s) (hs : s' ≤ s) :
    Q ∈ support_restricted_submodule_graded_ideal_witt_constructions p K m s' :=
  mem_iff_support_bound.2 fun a ha => hs.trans (mem_iff_support_bound.1 h a ha)

omit [Fact p.Prime] in
private theorem mem_nonpositive_param (Q : main_hypotheses_bundle_automorphic_transfer_framework_2 K (const_fin_fun 3 (m + 1))) (hs : s ≤ 0) : Q ∈ support_restricted_submodule_graded_ideal_witt_constructions p K m s :=
  mem_iff_support_bound.2 fun _ _ => hs.trans (by positivity)

omit [Fact p.Prime] in
private theorem support_submodule_mul_closed {Q R : main_hypotheses_bundle_automorphic_transfer_framework_2 K (const_fin_fun 3 (m + 1))} (h : Q ∈ support_restricted_submodule_graded_ideal_witt_constructions p K m s)
    (h' : R ∈ support_restricted_submodule_graded_ideal_witt_constructions p K m s') : Q * R ∈ support_restricted_submodule_graded_ideal_witt_constructions p K m (s + s') := by
  refine mem_iff_support_bound.2 fun a ha => ?_
  obtain ⟨b, hb, c, hc, rfl⟩ := product_support_decomposition_graded_ideal_witt_constructions ha
  rw [Finsupp.add_apply, Nat.cast_add, add_div]
  exact add_le_add (mem_iff_support_bound.1 h b hb) (mem_iff_support_bound.1 h' c hc)

private theorem valuation_set_monotone_valuation_set_filtration_properties {ι : Type} {dep : ι → ℕ} {ω : ι → ℝ} {γ γ' : ℝ} {Q : main_hypotheses_bundle_automorphic_transfer_framework_2 K dep}
    (h : Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω γ) (hγ : γ ≤ γ') : Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω γ' :=
  mem_closed_sublevel_iff.2 fun a ha => (mem_closed_sublevel_iff.1 h a ha).trans hγ

private theorem one_in_filtered_module_at_zero {ι : Type} {dep : ι → ℕ} {ω : ι → ℝ} :
    (1 : main_hypotheses_bundle_automorphic_transfer_framework_2 K dep) ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω 0 := by
  simpa using mem_set_mul_pow_grade (Submodule.zero_mem (weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω 0)) 0

private theorem ghost_component_nonneg {ι : Type} {dep : ι → ℕ} (a : spanning_communicator_condition dep) : 0 ≤ degree_2 p 1 a :=
  weighted_sum_nonneg_graded_ideal_witt_constructions (fun _ => by norm_num) a

private theorem membership_monotone_in_bound_graded_ideal_witt_constructions {v : Fin 3} {e : ℕ} {g g' : ℝ} (h : P ∈ derivative_constraint_submodule p K m v e g)
    (hg : g' ≤ g) : P ∈ derivative_constraint_submodule p K m v e g' :=
  membership_derivative_characterization.2 fun I => mem_monotone_decrease_graded_ideal_witt_constructions_2 (membership_derivative_characterization.1 h I) (sub_le_sub_right hg _)

private theorem zero_bound_membership (v : Fin 3) (e : ℕ) (P : main_hypotheses_bundle_automorphic_transfer_framework_2 K (const_fin_fun 2 (m + 1))) :
    P ∈ derivative_constraint_submodule p K m v e 0 :=
  membership_derivative_characterization.2 fun I => mem_nonpositive_param _ (sub_nonpos.2 (mul_nonneg (by positivity)
    (ghost_component_nonneg I)))

theorem membership_mul_additive_bound {v : Fin 3} {e : ℕ} {g g' : ℝ} (h : P ∈ derivative_constraint_submodule p K m v e g)
    (h' : P' ∈ derivative_constraint_submodule p K m v e g') : P * P' ∈ derivative_constraint_submodule p K m v e (g + g') := by
  classical
  refine membership_derivative_characterization.2 fun I => ?_
  rw [D_mul_eq_sum_antidiagonal, map_sum]
  refine Submodule.sum_mem _ fun q hq => ?_
  rw [map_mul]
  refine mem_monotone_decrease_graded_ideal_witt_constructions_2 (support_submodule_mul_closed (membership_derivative_characterization.1 h q.1) (membership_derivative_characterization.1 h' q.2)) (le_of_eq ?_)
  rw [← Finset.HasAntidiagonal.mem_antidiagonal.1 hq, total_degree_add]
  ring

theorem derivative_bound_shift {v : Fin 3} {e : ℕ} {g : ℝ} (h : P ∈ derivative_constraint_submodule p K m v e g)
    (I : spanning_communicator_condition (const_fin_fun 2 (m + 1))) : D p K I P ∈ derivative_constraint_submodule p K m v e (g - (e + m + 1) * degree_2 p 1 I) := by
  classical
  refine membership_derivative_characterization.2 fun J => ?_
  have hJI : D p K J (D p K I P) = (D p K J * D p K I) P := rfl
  rw [hJI, derivation_product_formula_graded_ideal_witt_constructions, LinearMap.sum_apply, map_sum]
  refine Submodule.sum_mem _ fun L hL => ?_
  rw [LinearMap.smul_apply, map_smul]
  refine Submodule.smul_mem _ _ (mem_monotone_decrease_graded_ideal_witt_constructions_2 (membership_derivative_characterization.1 h L) (le_of_eq ?_))
  have h_const_apply : iterated_power_tower_bounded_height_finiteness p (J + I) = iterated_power_tower_bounded_height_finiteness p J + iterated_power_tower_bounded_height_finiteness p I :=
    funext fun i => by simp only [iterated_power_tower_bounded_height_finiteness, Pi.add_apply, map_add]
  have total_coeff_degree : degree_2 p 1 L = degree_2 p 1 (J + I) := by
    rw [weight_one_eval_formula, weight_one_eval_formula 1 (J + I), (Set.Finite.mem_toFinset _).1 hL, h_const_apply]
  rw [total_coeff_degree, total_degree_add]
  ring

theorem one_in_weighted_poly_set : (1 : main_hypotheses_bundle_automorphic_transfer_framework_2 K (const_fin_fun 2 (m + 1))) ∈ expressible_by_small_circuit p K m r l 0 s := by
  refine membership_two_variable_characterization.2 ⟨fun _ => valuation_set_monotone_valuation_set_filtration_properties one_in_filtered_module_at_zero (by simp), fun v e _ _ => ?_⟩
  rw [zero_mul]; exact zero_bound_membership v e 1

theorem product_in_weighted_poly_set (h : P ∈ expressible_by_small_circuit p K m r l T s) (h' : P' ∈ expressible_by_small_circuit p K m r l T' s) :
    P * P' ∈ expressible_by_small_circuit p K m r l (T + T') s := by
  obtain ⟨hd, boolean_component_weight⟩ := membership_two_variable_characterization.1 h
  obtain ⟨hd', hv'⟩ := membership_two_variable_characterization.1 h'
  refine membership_two_variable_characterization.2 ⟨fun i => ?_, fun v e h1 h2 => ?_⟩
  · rw [add_mul]; exact mem_set_mul_add_grade (hd i) (hd' i)
  · rw [add_mul]; exact membership_mul_additive_bound (boolean_component_weight v e h1 h2) (hv' v e h1 h2)

theorem derivative_in_weighted_poly_set (h : P ∈ expressible_by_small_circuit p K m r l T s) {I : spanning_communicator_condition (const_fin_fun 2 (m + 1))}
    (hI : 2 * (m + 1) * degree_2 p 1 I ≤ T) : D p K I P ∈ expressible_by_small_circuit p K m r l T (s + 1) := by
  obtain ⟨hd, boolean_component_weight⟩ := membership_two_variable_characterization.1 h
  have moller_character_formula := ghost_component_nonneg (p := p) I
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have valuation_subring_integral : 0 ≤ T := le_trans (mul_nonneg (by positivity) moller_character_formula) hI
  refine membership_two_variable_characterization.2 ⟨fun i => valuation_set_monotone_valuation_set_filtration_properties (mem_set_div_grade I (hd i)) ?_, fun v e h1 h2 =>
    membership_monotone_in_bound_graded_ideal_witt_constructions (derivative_bound_shift (boolean_component_weight v e h1 h2) I) ?_⟩
  · have : 0 ≤ degree_2 p (coefficients_small_mod_p {i}) I := weighted_sum_nonneg_graded_ideal_witt_constructions (fun _ => by unfold coefficients_small_mod_p; split_ifs <;> norm_num) I
    nlinarith
  · have he : (1 : ℝ) ≤ e := Nat.one_le_cast.2 h1
    have he0 : (0 : ℝ) ≤ e := by linarith
    nlinarith [mul_nonneg (sub_nonneg.2 hI) he0, mul_nonneg (mul_nonneg moller_character_formula (sub_nonneg.2 he)) hm0,
      mul_nonneg moller_character_formula (sub_nonneg.2 he), mul_nonneg (mul_nonneg moller_character_formula he0) hm0]

theorem weighted_poly_set_monotone_in_degree (hl : 0 ≤ l) (hs : 0 ≤ s) (h0 : 0 ≤ T') (hT : T' ≤ T) (hd : (T - T') * l ≤ T) :
    expressible_by_small_circuit p K m r l T' s ≤ expressible_by_small_circuit p K m r l T (s + 1) := by
  intro Q hQ
  obtain ⟨const_in_ideal, h_zmod2⟩ := membership_two_variable_characterization.1 hQ
  refine membership_two_variable_characterization.2 ⟨fun i => valuation_set_monotone_valuation_set_filtration_properties (const_in_ideal i) ?_, fun v e h1 h2 => membership_monotone_in_bound_graded_ideal_witt_constructions (h_zmod2 v e h1 h2) ?_⟩
  · nlinarith [mul_le_mul_of_nonneg_right hT (add_nonneg hl hs)]
  · have he : (1 : ℝ) ≤ e := Nat.one_le_cast.2 h1
    nlinarith [mul_le_mul_of_nonneg_right hd (sub_nonneg.2 he),
      mul_nonneg (mul_nonneg (sub_nonneg.2 hT) hs) (by linarith : (0 : ℝ) ≤ e)]

private theorem weight_split_singleton (a : spanning_communicator_condition (const_fin_fun 2 (m + 1))) :
    degree_2 p 1 a = degree_2 p (coefficients_small_mod_p {0}) a + degree_2 p (coefficients_small_mod_p {1}) a := by
  simp [weight_one_eval_formula, Fin.sum_univ_two, coefficients_small_mod_p]

theorem weighted_poly_set_bound_by_height : expressible_by_small_circuit p K m r l T s ≤ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 (2 * (T * (l + s))) := by
  intro Q hQ
  have hd := (membership_two_variable_characterization.1 hQ).1
  refine mem_closed_sublevel_iff.2 fun a ha => ?_
  have h0 := mem_closed_sublevel_iff.1 (hd 0) a ha
  have h1 := mem_closed_sublevel_iff.1 (hd 1) a ha
  rw [weight_split_singleton a]
  linarith

variable (p m) in
private def ghost_component_weight_2 (v : tree_node_tree_pullback_submodule (const_fin_fun 3 (m + 1))) : ℤ := if v.1.1 = 1 then 0 else (p : ℤ) ^ v.1.2

omit [Fact p.Prime] in
private theorem ghost_component_verschiebung_property (σ : ℤ) (t : Fin 3) :
    valuation_weight_filtration.coeff_in_filter_scaled (valuation_weight_filtration.weight_filtration_valuation_weight_filtration K fun v => σ * ghost_component_weight_2 p m v) (if t = 1 then 0 else σ) m
      (teichm_ller_lift p (const_fin_fun 3 (m + 1)) K t) := by
  intro j hj
  have hj' : j < const_fin_fun 3 (m + 1) t := Nat.lt_succ_of_le hj
  have hc : (teichm_ller_lift p (const_fin_fun 3 (m + 1)) K t).coeff j = X (⟨(t, j), hj'⟩ : tree_node_tree_pullback_submodule (const_fin_fun 3 (m + 1))) := by
    simp [teichm_ller_lift, hj]
    rfl
  have hw : (if t = 1 then 0 else σ) * (p : ℤ) ^ j = σ * ghost_component_weight_2 p m ⟨(t, j), hj'⟩ := by
    by_cases ht : t = 1 <;> simp [ghost_component_weight_2, ht]
  rw [hc, hw]
  exact valuation_weight_filtration.monomial_in_finite_support_set _ _

private theorem scaled_element_satisfies_condition (σ : ℤ) (v : Fin 3) (e : ℕ) (i : Fin 2) :
    valuation_weight_filtration.coeff_in_filter_scaled (valuation_weight_filtration.weight_filtration_valuation_weight_filtration K fun v => σ * ghost_component_weight_2 p m v) σ m (option_elim_fun p K m v e i) := by
  have h0 : valuation_weight_filtration.coeff_in_filter_scaled (valuation_weight_filtration.weight_filtration_valuation_weight_filtration K fun v => σ * ghost_component_weight_2 p m v) σ m (teichm_ller_lift p (const_fin_fun 3 (m + 1)) K 0) :=
    (ghost_component_verschiebung_property σ 0).of_equality (by simp)
  have h1 : valuation_weight_filtration.coeff_in_filter_scaled (valuation_weight_filtration.weight_filtration_valuation_weight_filtration K fun v => σ * ghost_component_weight_2 p m v) 0 m (teichm_ller_lift p (const_fin_fun 3 (m + 1)) K 1) :=
    (ghost_component_verschiebung_property σ 1).of_equality (by simp)
  have h2 : valuation_weight_filtration.coeff_in_filter_scaled (valuation_weight_filtration.weight_filtration_valuation_weight_filtration K fun v => σ * ghost_component_weight_2 p m v) σ m (teichm_ller_lift p (const_fin_fun 3 (m + 1)) K 2) :=
    (ghost_component_verschiebung_property σ 2).of_equality (by simp)
  have hw : valuation_weight_filtration.coeff_in_filter_scaled (valuation_weight_filtration.weight_filtration_valuation_weight_filtration K fun v => σ * ghost_component_weight_2 p m v) σ m
      (teichm_ller_lift p (const_fin_fun 3 (m + 1)) K 1 ^ e * teichm_ller_lift p (const_fin_fun 3 (m + 1)) K 2) :=
    ((h1.pow e).mul h2).of_equality (by ring)
  have hd : valuation_weight_filtration.coeff_in_filter_scaled (valuation_weight_filtration.weight_filtration_valuation_weight_filtration K fun v => σ * ghost_component_weight_2 p m v) σ m
      (teichm_ller_lift p (const_fin_fun 3 (m + 1)) K 1 ^ e * teichm_ller_lift p (const_fin_fun 3 (m + 1)) K 2 -
        teichm_ller_lift p (const_fin_fun 3 (m + 1)) K 0) := by
    rw [sub_eq_add_neg]
    exact hw.add h0.neg_2
  fin_cases v <;> fin_cases i <;> simp [option_elim_fun, sig] <;> first | exact hw | exact h0 | exact hd

private theorem weight_of_support_element_graded_ideal_witt_constructions {v : Fin 3} {e : ℕ} {a : spanning_communicator_condition (const_fin_fun 2 (m + 1))} {c : K}
    {b : spanning_communicator_condition (const_fin_fun 3 (m + 1))} (hb : b ∈ (ev K _ (option_elim_fun p K m v e) (monomial a c)).support) :
    Finsupp.weight (ghost_component_weight_2 p m) b = ∑ i, (iterated_power_tower_bounded_height_finiteness p a i : ℤ) := by
  have key : ∀ σ : ℤ, Finsupp.weight (fun v => σ * ghost_component_weight_2 p m v) b ≤ σ * ∑ i, (iterated_power_tower_bounded_height_finiteness p a i : ℤ) := by
    intro σ
    refine valuation_weight_filtration.weight_filtration_mem_iff.1 (evaluation_in_valuation_filtration (Q := monomial a c) (valuation_weight_filtration.weight_filtration_valuation_weight_filtration K fun v => σ * ghost_component_weight_2 p m v)
      (valuation_weight_filtration.weighted_flag_monotone _) (fun c => ?_) (z := option_elim_fun p K m v e) (g := fun _ => σ)
      (fun i j hj => scaled_element_satisfies_condition σ v e i j (Nat.le_of_lt_succ hj)) ?_) b hb
    · rw [MvPolynomial.algebraMap_eq]
      exact valuation_weight_filtration.constant_in_flag_zero _ c
    · intro a' ha'
      obtain rfl := Finset.mem_singleton.1 (support_monomial_subset ha')
      exact le_of_eq (Finset.mul_sum _ _ _).symm
  have h_linear_map : ∀ σ : ℤ, Finsupp.weight (fun v => σ * ghost_component_weight_2 p m v) b =
      σ * Finsupp.weight (ghost_component_weight_2 p m) b := by
    intro σ
    simp only [Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have h1 := key 1
  have h2 := key (-1)
  rw [h_linear_map] at h1 h2
  linarith

private theorem support_element_weight_decomposition {v : Fin 3} {e : ℕ} {I : spanning_communicator_condition (const_fin_fun 2 (m + 1))}
    {b : spanning_communicator_condition (const_fin_fun 3 (m + 1))} (hb : b ∈ (ev K _ (option_elim_fun p K m v e) (D p K I P)).support) :
    ∃ a ∈ P.support, degree_2 p 1 a =
      (Finsupp.weight (ghost_component_weight_2 p m) b : ℤ) * ((p : ℝ) / (p : ℝ) ^ (m + 1)) + degree_2 p 1 I := by
  classical
  rw [(D p K I P).as_sum, map_sum] at hb
  obtain ⟨a', ha', hb'⟩ := Finset.mem_biUnion.1 (support_sum hb)
  obtain ⟨a, ha, hypotheses_imply_all_satisfying⟩ := derivation_support_bound ha'
  refine ⟨a, ha, ?_⟩
  rw [weight_of_support_element_graded_ideal_witt_constructions hb', weight_one_eval_formula, weight_one_eval_formula 1 I, hypotheses_imply_all_satisfying]
  simp only [Fin.sum_univ_two, Pi.add_apply, Pi.one_apply, one_mul, const_fin_fun]
  push_cast
  ring

private theorem unique_weight_component_in_sum {v : Fin 3} {e : ℕ} {g γ : ℝ} (h : P + P' ∈ derivative_constraint_submodule p K m v e g)
    (hP : ∀ a ∈ P.support, degree_2 p 1 a = γ) (hP' : ∀ a ∈ P'.support, degree_2 p 1 a ≠ γ) :
    P ∈ derivative_constraint_submodule p K m v e g := by
  refine membership_derivative_characterization.2 fun I => mem_iff_support_bound.2 fun b hb => ?_
  refine mem_iff_support_bound.1 (membership_derivative_characterization.1 h I) b ?_
  have h0 : (ev K _ (option_elim_fun p K m v e) (D p K I P')).coeff b = 0 := by
    by_contra kernel_nonzero
    obtain ⟨a', ha', e'⟩ := support_element_weight_decomposition (mem_support_iff.2 kernel_nonzero)
    obtain ⟨a, ha, e⟩ := support_element_weight_decomposition hb
    exact hP' a' ha' (e'.trans (e.symm.trans (hP a ha)))
  rw [map_add, map_add, mem_support_iff, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, h0,
    add_zero]
  exact mem_support_iff.1 hb

theorem nonzero_element_has_homogeneous_component (h : P ∈ expressible_by_small_circuit p K m r l T s) (h0 : P ≠ 0) :
    ∃ P₁ γ, P₁ ≠ 0 ∧ P₁ ∈ expressible_by_small_circuit p K m r l T s ∧ P₁ ∈ weight_eq_submodule p _ K 1 γ := by
  classical
  obtain ⟨a₀, ha₀⟩ := ne_zero_iff.1 h0
  set P₁ := weightedHomogeneousComponent
    (fun v : tree_node_tree_pullback_submodule (const_fin_fun 2 (m + 1)) => (1 : Fin 2 → ℝ) v.1.1 * dvd_map p v) (degree_2 p 1 a₀) P
  have c1 : ∀ a, degree_2 p 1 a = degree_2 p 1 a₀ → P₁.coeff a = P.coeff a := fun a ha =>
    (coeff_weightedHomogeneousComponent _ _ _).trans (ite_eq_left ha)
  have c2 : ∀ a, degree_2 p 1 a ≠ degree_2 p 1 a₀ → P₁.coeff a = 0 := fun a ha =>
    (coeff_weightedHomogeneousComponent _ _ _).trans (ite_eq_right ha)
  have s1 : ∀ a ∈ P₁.support, degree_2 p 1 a = degree_2 p 1 a₀ ∧ a ∈ P.support := by
    intro a ha
    have kernel_nonzero := mem_support_iff.1 ha
    by_cases hd : degree_2 p 1 a = degree_2 p 1 a₀
    · exact ⟨hd, mem_support_iff.2 (c1 a hd ▸ kernel_nonzero)⟩
    · exact absurd (c2 a hd) kernel_nonzero
  have s2 : ∀ a ∈ (P - P₁).support, degree_2 p 1 a ≠ degree_2 p 1 a₀ := by
    intro a ha hd
    rw [mem_support_iff, MvPolynomial.coeff_sub, c1 a hd, sub_self] at ha
    exact ha rfl
  obtain ⟨hd, boolean_component_weight⟩ := membership_two_variable_characterization.1 h
  have hsum : P₁ + (P - P₁) = P := by ring
  refine ⟨P₁, degree_2 p 1 a₀, ne_zero_iff.2 ⟨a₀, by rwa [c1 a₀ rfl]⟩, membership_two_variable_characterization.2 ⟨fun i =>
    mem_closed_sublevel_iff.2 fun a ha => mem_closed_sublevel_iff.1 (hd i) a (s1 a ha).2, fun v e h1 h2 =>
    unique_weight_component_in_sum (by rw [hsum]; exact boolean_component_weight v e h1 h2) (fun a ha => (s1 a ha).1) s2⟩,
    mem_gr_bner_basis_criterion.2 fun a ha => (s1 a ha).1⟩

theorem product_in_filtration_graded_ideal_witt_constructions (h : P ∈ span_product_submodule p K m r l T s δ) (h' : P' ∈ span_product_submodule p K m r l T' s δ') :
    P * P' ∈ span_product_submodule p K m r l (T + T') s (δ + δ') := by
  have hmem := Submodule.mul_mem_mul h h'
  rw [span_product_submodule, span_product_submodule, Submodule.span_mul_span] at hmem
  refine Submodule.span_mono ?_ hmem
  rintro _ ⟨_, ⟨P₁, h₁, A₁, hA₁, rfl⟩, _, ⟨P₂, h₂, A₂, hA₂, rfl⟩, rfl⟩
  exact ⟨P₁ * P₂, product_in_weighted_poly_set h₁ h₂, A₁ * A₂, mem_set_mul_add_grade hA₁ hA₂, by ring⟩

theorem power_in_filtration (h : P ∈ span_product_submodule p K m r l T s δ) (k : ℕ) :
    P ^ k ∈ span_product_submodule p K m r l (k * T) s (k * δ) := by
  induction k with
  | zero =>
    rw [pow_zero, Nat.cast_zero, zero_mul, zero_mul]
    exact Submodule.subset_span ⟨1, one_in_weighted_poly_set, 1, one_in_filtered_module_at_zero, (mul_one 1).symm⟩
  | succ k ih =>
    rw [pow_succ, Nat.cast_succ, add_one_mul, add_one_mul]
    exact product_in_filtration_graded_ideal_witt_constructions ih h

theorem filtration_monotone_graded_ideal_witt_constructions (h : expressible_by_small_circuit p K m r l T s ≤ expressible_by_small_circuit p K m r l T' s') (hδ : δ ≤ δ') :
    span_product_submodule p K m r l T s δ ≤ span_product_submodule p K m r l T' s' δ' := by
  refine Submodule.span_mono ?_
  rintro _ ⟨P₁, h₁, A, hA, rfl⟩
  exact ⟨P₁, h h₁, A, valuation_set_monotone_valuation_set_filtration_properties hA hδ, rfl⟩

end entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions
