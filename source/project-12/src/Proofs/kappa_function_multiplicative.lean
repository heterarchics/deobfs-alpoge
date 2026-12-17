module
public import Proofs.witt_vector_approximation
public import Proofs.witt_vector_evaluation
public import Proofs.graded_ideal_witt_constructions
public import Proofs.witt_vector_variables
public import Auxiliary.witt_teichmuller_twist
public import Auxiliary.mv_poly_weight_bounds

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.algebraic_independence_bounding.matrix_word_data.kappa_filtration_witt
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial bounded_height_framework.V.height_bound_assembly bounded_height_framework.V.graded_valuation_witt_vectors
open bounded_height_framework.height_bound_implications.Core (auxiliary_structure_system_frame equation_index_type)
open bounded_height_framework.height_bound_implications.shift_invariance_bounds (witt_mv_polynomial)

section Tower
variable {γ Φ B : Type} {s : ℕ} (𝓜 : auxiliary_structure_system_frame γ s Φ B) (κ : combinatorial_data_structure Φ B s)

theorem kappa_multiplicative {R : Type} [CommRing R] (v w : Φ → R) (u : Bool → Rˣ) :
    κ.sub_fin_succ 𝓜 (v * w) u = κ.sub_fin_succ 𝓜 v u * κ.sub_fin_succ 𝓜 w 1 := by
  funext i
  rcases i with (_ | g) | (_ | i) | i <;> simp [combinatorial_data_structure.sub_fin_succ] <;> ring

theorem kappa_truncated_multiplicative {R : Type} [CommRing R] (l D : ℕ) (v w : Φ → R) (u : Bool → Rˣ) :
    κ.defect_term 𝓜 l D (v * w) u = κ.defect_term 𝓜 l D v u * κ.defect_term 𝓜 l D w 1 := by
  simp [combinatorial_data_structure.defect_term]
  ring

theorem real_weighted_sum_add {R : Type} [CommRing R] (l D D' : ℕ) (v : Φ → R) (u : Bool → Rˣ) :
    κ.defect_term 𝓜 l (D + D') v u = κ.defect_term 𝓜 l D v u * v κ.top ^ D' := by
  simp only [combinatorial_data_structure.defect_term, pow_add]
  ring

theorem map_commutes_kappa_filtration_witt {R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R') (v : Φ → R)
    (u : Bool → Rˣ) (i : tower_data_probabilistic_independence_bounds Φ s) :
    κ.sub_fin_succ 𝓜 (fun g => f (v g)) (fun b => Units.map f (u b)) i = f (κ.sub_fin_succ 𝓜 v u i) := by
  rcases i with (_ | g) | (_ | i) | i <;> simp [combinatorial_data_structure.sub_fin_succ, ← map_zpow]

theorem d_map_commutes {R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R') (l D : ℕ) (v : Φ → R)
    (u : Bool → Rˣ) :
    κ.defect_term 𝓜 l D (fun g => f (v g)) (fun b => Units.map f (u b)) = f (κ.defect_term 𝓜 l D v u) := by
  simp [combinatorial_data_structure.defect_term, ← map_inv, ← map_pow]

theorem truncate_congruence_kappa_filtration_witt {p : ℕ} [Fact p.Prime] {R : Type} [CommRing R] (n : ℕ)
    {v v' : Φ → WittVector p R} (u : Bool → (WittVector p R)ˣ)
    (h : ∀ g, WittVector.truncate n (v g) = WittVector.truncate n (v' g)) (i : tower_data_probabilistic_independence_bounds Φ s) :
    WittVector.truncate n (κ.sub_fin_succ 𝓜 v u i) = WittVector.truncate n (κ.sub_fin_succ 𝓜 v' u i) := by
  rcases i with (_ | g) | (_ | i) | i <;> simp [combinatorial_data_structure.sub_fin_succ, h]

theorem d_coeff_zero_formula {p : ℕ} [Fact p.Prime] {R : Type} [CommRing R] (l D : ℕ)
    (v : Φ → WittVector p R) (u : Bool → (WittVector p R)ˣ) :
    (κ.defect_term 𝓜 l D v u).coeff 0 = (v (𝓜.lattice_elem_from_scalars κ.frame)).coeff 0 ^ l * (v κ.top).coeff 0 ^ D *
      ((((u κ.side)⁻¹ ^ κ.N : (WittVector p R)ˣ) : WittVector p R)).coeff 0 := by
  simp only [combinatorial_data_structure.defect_term, ← WittVector.constantCoeff_apply, map_mul, map_pow]
end Tower

section Weight
variable (p : ℕ) [Fact p.Prime]

def weight_power_map {ι : Type} {dep : ι → ℕ} (a : grid_index_type dep) : ℤ :=
  Finsupp.weight (fun v : tree_node_tree_pullback_submodule dep => (p : ℤ) ^ v.1.2) a

omit [Fact p.Prime] in
theorem weight_additive_witt_vector_weighted_filtration {ι : Type} {dep : ι → ℕ} (a b : grid_index_type dep) :
    weight_power_map p (a + b) = weight_power_map p a + weight_power_map p b := map_add _ _ _

omit [Fact p.Prime] in
theorem zero_eq_zero_kappa_filtration_witt {ι : Type} {dep : ι → ℕ} : weight_power_map p (0 : grid_index_type dep) = 0 :=
  map_zero _

theorem p_pow_relation {ι : Type} (n : ℕ) (a : grid_index_type fun _ : ι => n) :
    dual_vector_sum_formula p 1 a * (p : ℝ) ^ n = p * (weight_power_map p a : ℝ) := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  simp only [dual_vector_sum_formula, weight_power_map, Finsupp.weight_apply, Finsupp.sum, Int.cast_sum, Finset.sum_mul,
    Finset.mul_sum, nsmul_eq_mul, Int.cast_mul, Int.cast_natCast, Int.cast_pow, Pi.one_apply,
    one_mul, monomial_weight]
  refine Finset.sum_congr rfl fun v _ => ?_
  field_simp
  ring

theorem le_iff_bound {ι : Type} {n : ℕ} (hn : 0 < n) (a : grid_index_type fun _ : ι => n) (k : ℝ) :
    dual_vector_sum_formula p 1 a ≤ k ↔ (weight_power_map p a : ℝ) ≤ k * (p : ℝ) ^ (n - 1) := by
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  have e := p_pow_relation p n a
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [pow_succ'] at e
  have e' : (weight_power_map p a : ℝ) = dual_vector_sum_formula p 1 a * (p : ℝ) ^ m :=
    mul_left_cancel₀ hp.ne' (by rw [← e]; ring)
  rw [Nat.add_sub_cancel, e']
  exact ⟨fun h => mul_le_mul_of_nonneg_right h (pow_pos hp m).le,
    fun h => le_of_mul_le_mul_right h (pow_pos hp m)⟩

theorem C_mem {K ι : Type} [CommRing K] {dep : ι → ℕ} (c : K) :
    (C c : computable_with_exp_bound K dep) ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 0 := by
  classical
  rw [mem_closed_sublevel_iff]
  intro a ha
  rw [mem_support_iff, coeff_C] at ha
  split_ifs at ha with h
  · rw [← h]; exact (map_zero _).le
  · exact absurd rfl ha
end Weight

section Filtration
variable (p : ℕ) [Fact p.Prime] {K : Type} [CommRing K] {Φ ι κ : Type} (n : ℕ) (N : ℝ)

def filtered_add_subgroup (x : ℤ) :
    AddSubgroup (computable_with_exp_bound (computable_with_exp_bound (computable_with_exp_bound K fun _ : Φ => n) fun _ : ι => n) fun _ : κ => n) where
  carrier := {G | ∀ J a, (G.coeff J).coeff a ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 (N * dual_vector_sum_formula p 1 J) ∧
    (x < weight_power_map p a → (G.coeff J).coeff a = 0)}
  zero_mem' := fun J a => ⟨by simp, fun _ => by simp⟩
  add_mem' := fun {G H} hG hH J a => by
    have e : ((G + H).coeff J).coeff a = (G.coeff J).coeff a + (H.coeff J).coeff a := by simp
    refine ⟨?_, fun h => ?_⟩
    · rw [e]; exact add_mem (hG J a).1 (hH J a).1
    · rw [e, (hG J a).2 h, (hH J a).2 h, add_zero]
  neg_mem' := fun {G} hG J a => by
    refine ⟨?_, fun h => ?_⟩
    · rw [coeff_neg, coeff_neg]; exact neg_mem (hG J a).1
    · rw [coeff_neg, coeff_neg, (hG J a).2 h, neg_zero]

variable {p n N}

omit [Fact p.Prime] in
theorem filtered_add_subgroup_mem_iff {x : ℤ} {G : computable_with_exp_bound (computable_with_exp_bound (computable_with_exp_bound K fun _ : Φ => n) fun _ : ι => n) fun _ : κ => n} :
    G ∈ filtered_add_subgroup (ι := ι) (κ := κ) p n N x ↔ ∀ J a,
      (G.coeff J).coeff a ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 (N * dual_vector_sum_formula p 1 J) ∧
        (x < weight_power_map p a → (G.coeff J).coeff a = 0) := Iff.rfl

omit [Fact p.Prime] in
theorem C_C_mem_filtered_subgroup {h : computable_with_exp_bound K fun _ : Φ => n} (hh : h ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 0) {x : ℤ} (hx : 0 ≤ x) :
    (C (C h) : computable_with_exp_bound (computable_with_exp_bound (computable_with_exp_bound K fun _ : Φ => n) fun _ : ι => n) fun _ : κ => n) ∈
      filtered_add_subgroup p n N x := by
  classical
  intro J a
  rw [coeff_C]
  split_ifs with left_kernel_of_one_minus_eps
  · rw [coeff_C]
    split_ifs with ha
    · subst left_kernel_of_one_minus_eps ha
      refine ⟨by simpa [dual_vector_sum_formula] using hh, fun h => ?_⟩
      rw [zero_eq_zero_kappa_filtration_witt] at h
      exact absurd hx (not_le.2 h)
    · exact ⟨zero_mem _, fun _ => rfl⟩
  · exact ⟨by simp, fun _ => by simp⟩

omit [Fact p.Prime] in
theorem mv_polynomial_map_C_mem_filtered {P : computable_with_exp_bound (computable_with_exp_bound K fun _ : Φ => n) fun _ : κ => n}
    (hP : ∀ J, P.coeff J ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 (N * dual_vector_sum_formula p 1 J)) :
    (MvPolynomial.map C P : computable_with_exp_bound (computable_with_exp_bound (computable_with_exp_bound K fun _ : Φ => n) fun _ : ι => n) fun _ : κ => n) ∈
      filtered_add_subgroup p n N 0 := by
  classical
  intro J a
  rw [coeff_map, coeff_C]
  split_ifs with ha
  · subst ha
    exact ⟨hP J, fun h => absurd h (by rw [zero_eq_zero_kappa_filtration_witt]; exact lt_irrefl 0)⟩
  · exact ⟨zero_mem _, fun _ => rfl⟩

theorem C_X_mem_filtered_subgroup (v : tree_node_tree_pullback_submodule fun _ : ι => n) :
    (C (X v) : computable_with_exp_bound (computable_with_exp_bound (computable_with_exp_bound K fun _ : Φ => n) fun _ : ι => n) fun _ : κ => n) ∈
      filtered_add_subgroup p n N ((p : ℤ) ^ v.1.2) := by
  classical
  intro J a
  rw [coeff_C]
  split_ifs with left_kernel_of_one_minus_eps
  · subst left_kernel_of_one_minus_eps
    rw [coeff_X]
    split_ifs with ha
    · exact ⟨by simpa [dual_vector_sum_formula] using C_mem p (1 : K),
        fun h => absurd h (by subst ha; simp [weight_power_map, Finsupp.weight_single])⟩
    · exact ⟨zero_mem _, fun _ => rfl⟩
  · exact ⟨by simp, fun _ => by simp⟩

variable (p n N) in
def filtration_is_ring_filter : valuation_weight_filtration.step_function_structure_entropy_decomposition_determinant (computable_with_exp_bound (computable_with_exp_bound (computable_with_exp_bound K fun _ : Φ => n) fun _ : ι => n) fun _ : κ => n) where
  F := filtered_add_subgroup p n N
  one := by simpa using C_C_mem_filtered_subgroup (ι := ι) (κ := κ) (N := N) (C_mem p (1 : K)) le_rfl
  mul := by
    classical
    intro x y G H hG hH J a
    rw [coeff_mul, coeff_sum]
    refine ⟨sum_mem fun q hq => ?_, fun h => Finset.sum_eq_zero fun q hq => ?_⟩
    · rw [coeff_mul]
      refine sum_mem fun r _ => ?_
      have left_kernel_of_one_minus_eps := Finset.HasAntidiagonal.mem_antidiagonal.1 hq
      have := mul_mem_valuation_set_graded_ideal_witt_constructions_2 (hG q.1 r.1).1 (hH q.2 r.2).1
      rwa [← mul_add, ← support_sum_bound_add, left_kernel_of_one_minus_eps] at this
    · rw [coeff_mul]
      refine Finset.sum_eq_zero fun r hr => ?_
      rw [← Finset.HasAntidiagonal.mem_antidiagonal.1 hr, weight_additive_witt_vector_weighted_filtration] at h
      rcases lt_or_ge x (weight_power_map p r.1) with h1 | h1
      · rw [(hG q.1 r.1).2 h1, zero_mul]
      · rw [(hH q.2 r.2).2 (by linarith), mul_zero]

theorem filtration_monotone_witt_vector_weighted_filtration : Monotone (filtration_is_ring_filter (K := K) (Φ := Φ) (ι := ι) (κ := κ) p n N).F :=
  fun _ _ hxy _ hG J a => ⟨(hG J a).1, fun h => (hG J a).2 (lt_of_le_of_lt hxy h)⟩

theorem algebraMap_mem_F_zero (c : K) :
    algebraMap K (computable_with_exp_bound (computable_with_exp_bound (computable_with_exp_bound K fun _ : Φ => n) fun _ : ι => n) fun _ : κ => n) c ∈
      (filtration_is_ring_filter p n N).F 0 := by
  have : algebraMap K (computable_with_exp_bound (computable_with_exp_bound (computable_with_exp_bound K fun _ : Φ => n) fun _ : ι => n) fun _ : κ => n) c =
      C (C (C c)) := rfl
  rw [this]
  exact C_C_mem_filtered_subgroup (C_mem p c) le_rfl

omit [Fact p.Prime] in
theorem pow_mem_f_zero {S : Type} [CommRing S] (Ψ : valuation_weight_filtration.step_function_structure_entropy_decomposition_determinant S) {a : S} (ha : a ∈ Ψ.F 0) (r : ℕ) :
    a ^ r ∈ Ψ.F 0 := by
  induction r with
  | zero => simpa using Ψ.one
  | succ r ih => simpa [pow_succ] using Ψ.mul ih ha
end Filtration

section Universal
variable (p : ℕ) [Fact p.Prime] {K : Type} [CommRing K] {γ Φ B : Type} {s : ℕ}
  (𝓜 : auxiliary_structure_system_frame γ s Φ B) (κ : combinatorial_data_structure Φ B s) (n : ℕ)

def witt_vector_lift_witt_vector_weighted_filtration (ρ : main_hypothesis_structure_valuation_geometric_conditions_2 p Φ (computable_with_exp_bound (computable_with_exp_bound K fun _ : Φ => n) fun _ : Fin s => n)) :
    main_hypothesis_structure_valuation_geometric_conditions_2 p Φ (computable_with_exp_bound (computable_with_exp_bound (computable_with_exp_bound K fun _ : Φ => n) fun _ : tower_data_probabilistic_independence_bounds Φ s => n) fun _ : Fin s => n) :=
  fun f => 1 + WittVector.map (MvPolynomial.map C) (ρ f)

def witt_frobenius_map :
    main_hypothesis_structure_valuation_geometric_conditions_2 p (tower_data_probabilistic_independence_bounds Φ s) (computable_with_exp_bound (computable_with_exp_bound (computable_with_exp_bound K fun _ : Φ => n) fun _ : tower_data_probabilistic_independence_bounds Φ s => n) fun _ : Fin s => n) :=
  main_hypothesis_structure_valuation_geometric_conditions_2.map C (teichm_ller_lift p (fun _ : tower_data_probabilistic_independence_bounds Φ s => n) (computable_with_exp_bound K fun _ : Φ => n))

def coeff_power_times_eval (l E : ℕ) (ρ : main_hypothesis_structure_valuation_geometric_conditions_2 p Φ (computable_with_exp_bound (computable_with_exp_bound K fun _ : Φ => n) fun _ : Fin s => n))
    (R : computable_with_exp_bound K fun _ : tower_data_probabilistic_independence_bounds Φ s => n) :
    computable_with_exp_bound (computable_with_exp_bound (computable_with_exp_bound K fun _ : Φ => n) fun _ : tower_data_probabilistic_independence_bounds Φ s => n) fun _ : Fin s => n :=
  (κ.defect_term 𝓜 l E (witt_vector_lift_witt_vector_weighted_filtration p n ρ) 1).coeff 0 ^ p ^ (n - 1) *
    ev K _ (witt_frobenius_map p n * κ.sub_fin_succ 𝓜 (witt_vector_lift_witt_vector_weighted_filtration p n ρ) 1) R

variable {p} in
theorem witt_coeff_vanishes_under_hypothesis {S : Type} [CommRing S] {Ψ : valuation_weight_filtration.step_function_structure_entropy_decomposition_determinant S} {m : ℕ} {w : Φ → WittVector p S}
    (hw : ∀ f, valuation_weight_filtration.coeff_in_filter_scaled Ψ 0 m (w f)) (i : tower_data_probabilistic_independence_bounds Φ s) : valuation_weight_filtration.coeff_in_filter_scaled Ψ 0 m (κ.sub_fin_succ 𝓜 w 1 i) := by
  rcases i with (_ | g) | (_ | i) | i
  · simpa [combinatorial_data_structure.sub_fin_succ] using hw (𝓜.inv κ.top)
  · simpa [combinatorial_data_structure.sub_fin_succ] using (hw g).mul (hw (𝓜.inv κ.top))
  · simpa [combinatorial_data_structure.sub_fin_succ] using (valuation_weight_filtration.coeff_in_filter_scaled.one_2 : valuation_weight_filtration.coeff_in_filter_scaled Ψ 0 m (1 : WittVector p S))
  · simpa [combinatorial_data_structure.sub_fin_succ] using hw (𝓜.fr κ.frame i)
  · simpa [combinatorial_data_structure.sub_fin_succ] using hw (𝓜.inv (𝓜.fr κ.frame i))

variable {p κ n} in
theorem coeff_power_eval_filtration_bound (hn : 0 < n) (N : ℝ) (ρ : main_hypothesis_structure_valuation_geometric_conditions_2 p Φ (computable_with_exp_bound (computable_with_exp_bound K fun _ : Φ => n) fun _ : Fin s => n))
    (hρ : ∀ f, ∀ j < n, ∀ J, ((ρ f).coeff j).coeff J ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 (N * dual_vector_sum_formula p 1 J)) (l E k : ℕ)
    (R : computable_with_exp_bound K fun _ : tower_data_probabilistic_independence_bounds Φ s => n) (hR : R ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 k) :
    coeff_power_times_eval p 𝓜 κ n l E ρ R ∈ (filtration_is_ring_filter p n N).F ((k : ℤ) * (p : ℤ) ^ (n - 1)) := by
  set Ψ := filtration_is_ring_filter (K := K) (Φ := Φ) (ι := tower_data_probabilistic_independence_bounds Φ s) (κ := Fin s) p n N
  have hw : ∀ f, valuation_weight_filtration.coeff_in_filter_scaled Ψ 0 (n - 1) (witt_vector_lift_witt_vector_weighted_filtration p n ρ f) := fun f =>
    valuation_weight_filtration.coeff_in_filter_scaled.one_2.add fun j hj => by
      rw [WittVector.map_coeff, zero_mul]
      exact mv_polynomial_map_C_mem_filtered (hρ f j (by omega))
  have morphism_evaluation_at_points : ∀ i, valuation_weight_filtration.coeff_in_filter_scaled Ψ 1 (n - 1) (witt_frobenius_map p n i) := fun i j hj => by
    rw [witt_frobenius_map, main_hypothesis_structure_valuation_geometric_conditions_2.map, WittVector.map_coeff, variable_filtration_witt_coefficient.artin_schreier_polynomial_coeff (by omega : j < n),
      one_mul]
    exact C_X_mem_filtered_subgroup _
  have hg : valuation_weight_filtration.coeff_in_filter_scaled Ψ 0 (n - 1) (κ.defect_term 𝓜 l E (witt_vector_lift_witt_vector_weighted_filtration p n ρ) 1) := by
    simp only [combinatorial_data_structure.defect_term, Pi.one_apply, inv_one, one_pow, Units.val_one, mul_one]
    exact (((hw _).pow l).mul ((hw _).pow E)).approx_eq_gamma (by ring)
  have scaled_eval_bound : (κ.defect_term 𝓜 l E (witt_vector_lift_witt_vector_weighted_filtration p n ρ) 1).coeff 0 ^ p ^ (n - 1) ∈ Ψ.F 0 :=
    pow_mem_f_zero Ψ (by simpa using hg 0 (Nat.zero_le _)) _
  have hz : ∀ i, valuation_weight_filtration.coeff_in_filter_scaled Ψ 1 (n - 1) (witt_frobenius_map p n i * κ.sub_fin_succ 𝓜 (witt_vector_lift_witt_vector_weighted_filtration p n ρ) 1 i) :=
    fun i => ((morphism_evaluation_at_points i).mul (witt_coeff_vanishes_under_hypothesis 𝓜 κ hw i)).approx_eq_gamma (by ring)
  have homogeneous_form_eval_diophantine_approximation_main_2 : ev K _ (witt_frobenius_map p n * κ.sub_fin_succ 𝓜 (witt_vector_lift_witt_vector_weighted_filtration p n ρ) 1) R ∈
      Ψ.F ((k : ℤ) * (p : ℤ) ^ (n - 1)) := by
    refine valuation_weight_filtration.step_function_structure_entropy_decomposition_determinant.aeval_in_filtered_ring_bounded_weight Ψ filtration_monotone_witt_vector_weighted_filtration algebraMap_mem_F_zero (fun v => (p : ℤ) ^ v.1.2) _ _ R
      (fun v _ => ?_) fun a ha => ?_
    · have := hz v.1.1 v.1.2 (by have h := v.2; change _ < n at h; omega)
      rw [one_mul] at this
      exact this
    · have := (le_iff_bound p hn a k).1 (mem_closed_sublevel_iff.1 hR a ha)
      change weight_power_map p a ≤ _
      exact_mod_cast this
  unfold coeff_power_times_eval
  simpa only [zero_add] using Ψ.mul scaled_eval_bound homogeneous_form_eval_diophantine_approximation_main_2
end Universal

section Clear
variable (p : ℕ) [Fact p.Prime] {K : Type} [Field K] [CharP K p] {γ Φ B : Type} {s : ℕ}
  (𝓜 : auxiliary_structure_system_frame γ s Φ B) (κ : combinatorial_data_structure Φ B s)

def option_to_sum_algebra_map (n : ℕ) : computable_with_exp_bound K (fun _ : Option Φ => n) →ₐ[K] computable_with_exp_bound K fun _ : tower_data_probabilistic_independence_bounds Φ s => n :=
  ev K _ fun o => teichm_ller_lift p (fun _ : tower_data_probabilistic_independence_bounds Φ s => n) K (Sum.inl o)

variable {p} in
omit [Fact p.Prime] [CharP K p] in
theorem eval_sum_inl_map {n : ℕ} {S : Type} [CommRing S] [Algebra K S] (z : main_hypothesis_structure_valuation_geometric_conditions_2 p (tower_data_probabilistic_independence_bounds Φ s) S)
    (X : computable_with_exp_bound K fun _ : Option Φ => n) :
    ev K _ z (option_to_sum_algebra_map p n X) = ev K _ (fun o => z (Sum.inl o)) X := by
  have h : (ev K _ z).comp (option_to_sum_algebra_map (s := s) p n) = ev K _ (fun o => z (Sum.inl o)) := by
    refine algHom_ext fun v => ?_
    simp only [AlgHom.comp_apply, option_to_sum_algebra_map, ev_X_eq_coeff]
    rw [variable_filtration_witt_coefficient.artin_schreier_polynomial_coeff (dep := fun _ : tower_data_probabilistic_independence_bounds Φ s => n) (l := Sum.inl v.1.1) v.2, ev_X_eq_coeff]
    rfl
  exact DFunLike.congr_fun h X

variable {p} in
omit [CharP K p] in
theorem map_preserves_filtration {n : ℕ} (hn : 0 < n) {X : computable_with_exp_bound K fun _ : Option Φ => n} {c : ℝ}
    (hX : X ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 c) : option_to_sum_algebra_map (s := s) p n X ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 c := by
  have h : aeval (fun v : tree_node_tree_pullback_submodule (fun _ : Option Φ => n) =>
      (teichm_ller_lift p (fun _ : tower_data_probabilistic_independence_bounds Φ s => n) K (Sum.inl v.1.1)).coeff v.1.2) X ∈
      (valuation_weight_filtration.weight_filtration_valuation_weight_filtration K fun v : tree_node_tree_pullback_submodule (fun _ : tower_data_probabilistic_independence_bounds Φ s => n) => (p : ℤ) ^ v.1.2).F
        ⌊c * (p : ℝ) ^ (n - 1)⌋ := by
    refine valuation_weight_filtration.step_function_structure_entropy_decomposition_determinant.aeval_in_filtered_ring_bounded_weight _ (valuation_weight_filtration.weight_filtration_monotone _)
      (fun a => by rw [MvPolynomial.algebraMap_eq]; exact valuation_weight_filtration.constant_in_weight_filtration_zero _ a)
      (fun v : tree_node_tree_pullback_submodule (fun _ : Option Φ => n) => (p : ℤ) ^ v.1.2) _ _ X (fun v _ => ?_)
      fun a ha => ?_
    · rw [variable_filtration_witt_coefficient.artin_schreier_polynomial_coeff v.2]
      exact valuation_weight_filtration.variable_in_weight_filtration_valuation_weight_filtration _ _
    · exact Int.le_floor.2 (by exact_mod_cast (le_iff_bound p hn a c).1 (mem_closed_sublevel_iff.1 hX a ha))
  have e : option_to_sum_algebra_map (s := s) p n X = aeval (fun v : tree_node_tree_pullback_submodule (fun _ : Option Φ => n) =>
      (teichm_ller_lift p (fun _ : tower_data_probabilistic_independence_bounds Φ s => n) K (Sum.inl v.1.1)).coeff v.1.2) X := rfl
  rw [e, mem_closed_sublevel_iff]
  intro b hb
  rw [le_iff_bound p hn]
  exact (Int.cast_le.2 (h b hb)).trans (Int.floor_le _)

variable {p 𝓜 κ} in
theorem exists_polynomial_witt_evaluation [Finite Φ] (clear : evaluation_extension_property_graded_valuation_witt_vectors) {n : ℕ} (hn : 0 < n) (c k : ℕ)
    (H : computable_with_exp_bound (computable_with_exp_bound K fun _ : Φ => n) fun _ : tower_data_probabilistic_independence_bounds Φ s => n)
    (hH : ∀ a, H.coeff a ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 c ∧
      ((k : ℤ) * (p : ℤ) ^ (n - 1) < weight_power_map p a → H.coeff a = 0)) :
    ∃ R' : computable_with_exp_bound K (fun _ : tower_data_probabilistic_independence_bounds Φ s => n), R' ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 (k + n * c : ℕ) ∧
      ∀ (S : Type) [CommRing S] [Algebra K S] (v : main_hypothesis_structure_valuation_geometric_conditions_2 p Φ S) (u : Bool → (WittVector p S)ˣ),
        ev K _ (κ.sub_fin_succ 𝓜 v u) R' = ((v (𝓜.inv κ.top)).coeff 0 ^ p ^ (n - 1)) ^ (n * c) *
          aevalTower (ev K _ v) (fun x => (κ.sub_fin_succ 𝓜 v u x.1.1).coeff x.1.2) H := by
  classical
  have := Fintype.ofFinite Φ
  have hc := fun (h : computable_with_exp_bound K fun _ : Φ => n) (hh : h ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 c) => clear p K Φ n c h hn hh
  choose sign_order_encard_bounds h_sign_order_bounds h_sign_order_bound using hc
  refine ⟨∑ a ∈ H.support, monomial a 1 * option_to_sum_algebra_map p n (sign_order_encard_bounds (H.coeff a) (hH a).1),
    sum_mem fun a ha => ?_, ?_⟩
  · have hk : dual_vector_sum_formula p 1 a ≤ k := by
      rw [le_iff_bound p hn]
      by_contra h'
      exact mem_support_iff.1 ha ((hH a).2 (by exact_mod_cast not_le.1 h'))
    have h1 : (monomial a 1 : computable_with_exp_bound K fun _ : tower_data_probabilistic_independence_bounds Φ s => n) ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 k := by
      rw [mem_closed_sublevel_iff]
      intro b hb
      rw [Finset.mem_singleton.1 (support_monomial_subset hb)]
      exact hk
    have h2 := map_preserves_filtration (s := s) hn (c := ((n * c : ℕ) : ℝ))
      (mem_closed_sublevel_iff.2 fun b hb => le_of_eq (mem_valuation_set_iff_val_eq.1 (h_sign_order_bounds (H.coeff a) (hH a).1) b hb))
    simpa using mul_mem_valuation_set_graded_ideal_witt_constructions_2 h1 h2
  · intro S _ _ v u
    have hm : ∀ (a : grid_index_type fun _ : tower_data_probabilistic_independence_bounds Φ s => n) (r : computable_with_exp_bound K fun _ : Φ => n),
        aevalTower (ev K _ v) (fun x => (κ.sub_fin_succ 𝓜 v u x.1.1).coeff x.1.2) (monomial a r) =
          ev K _ v r * ev K _ (κ.sub_fin_succ 𝓜 v u) (monomial a 1) := fun a r => by
      change eval₂ (ev K (fun _ : Φ => n) v).toRingHom (fun x : tree_node_tree_pullback_submodule (fun _ : tower_data_probabilistic_independence_bounds Φ s => n) =>
        (κ.sub_fin_succ 𝓜 v u x.1.1).coeff x.1.2) (monomial a r) = _
      simp only [eval₂_monomial, ev, aeval_monomial, map_one, one_mul]
      rfl
    rw [map_sum]
    conv_rhs => rw [H.as_sum, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    have e : (fun o : Option Φ => κ.sub_fin_succ 𝓜 v u (Sum.inl o)) =
        fun o => o.elim 1 v * v (𝓜.inv κ.top) := rfl
    rw [map_mul, eval_sum_inl_map, e, h_sign_order_bound _ _ S (v (𝓜.inv κ.top)) v, hm]
    ring
end Clear

section Points
variable {γ Φ B : Type} {s : ℕ} (𝓜 : auxiliary_structure_system_frame γ s Φ B)

theorem ring_hom_preserves_condition {S S' : Type} [CommRing S] [CommRing S'] (f : S →+* S') {c : γ → S}
    {T : Fin s → S} {Θ : S} {v : Φ → S} (h : solution_triple_condition_graded_valuation_witt_vectors 𝓜 c T Θ v) :
    solution_triple_condition_graded_valuation_witt_vectors 𝓜 (fun g => f (c g)) (fun i => f (T i)) (f Θ) (fun g => f (v g)) := by
  have e1 : ∀ P, ring_hom_from_pq (fun g => f (c g)) (fun i => f (T i)) P = f (ring_hom_from_pq c T P) := fun P => by
    rw [ring_hom_from_pq, ring_hom_from_pq, coe_eval₂Hom, coe_eval₂Hom, eval₂_comp_left]
    congr 1
    · exact RingHom.ext_int _ _
    · funext x
      cases x <;> rfl
  have e2 : ∀ a, poly_eval_via_split_hom (fun g => f (c g)) (fun i => f (T i)) (f Θ) a =
      f (poly_eval_via_split_hom c T Θ a) := fun a => by
    rw [poly_eval_via_split_hom, poly_eval_via_split_hom, Polynomial.hom_eval₂]
    congr 1
    exact RingHom.ext e1
  obtain ⟨h1, h2, h3⟩ := h
  exact ⟨by rw [e1]; exact h1.map f, by rw [e2, h2, map_zero],
    fun g => by rw [e1, e2, ← map_mul, h3]⟩

theorem ring_hom_preserves_vanishing {R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R')
    {I : Ideal (MvPolynomial γ ℤ)} {c : γ → R} (h : ideal_vanishes_at_point_diophantine_approximation_framework_2_2 I c) :
    ideal_vanishes_at_point_diophantine_approximation_framework_2_2 I fun g => f (c g) := fun P hP => by
  have h0 := congrArg f (h P hP)
  rw [map_zero, aeval_def, eval₂_comp_left] at h0
  rw [aeval_def, ← h0]
  congr 1
  exact RingHom.ext_int _ _
end Points

section Trunc
variable (p : ℕ) [Fact p.Prime]

omit [Fact p.Prime] in
theorem eval_of_map_C_eq_map {K S ι : Type} [CommRing K] [CommRing S] [Algebra K S] {dep : ι → ℕ}
    (Q : computable_with_exp_bound K dep) : ev K dep (teichm_ller_lift p dep S) Q = MvPolynomial.map (algebraMap K S) Q := by
  have : ev K dep (teichm_ller_lift p dep S) = mapAlgHom (Algebra.ofId K S) := by
    refine algHom_ext fun v => ?_
    rw [ev_X_eq_coeff, variable_filtration_witt_coefficient.coeff_variable_eq_X (p := p), mapAlgHom_apply, map_X]
  exact DFunLike.congr_fun this Q

theorem ev_map_C_commutes {K S ι σ : Type} [CommRing K] [CommRing S] [Algebra K S] {dep : ι → ℕ}
    (z : main_hypothesis_structure_valuation_geometric_conditions_2 p ι S) (Q : computable_with_exp_bound K dep) :
    ev K dep (main_hypothesis_structure_valuation_geometric_conditions_2.map (C : S →+* MvPolynomial σ S) z) Q = C (ev K dep z Q) :=
  (ev_map_commute (IsScalarTower.toAlgHom K S (MvPolynomial σ S)) z Q).symm

variable (S : Type) [CommRing S] (s n t : ℕ)

def truncation_ideal_witt_vector_truncation_3 : Ideal (computable_with_exp_bound S fun _ : Fin s => n) :=
  Ideal.span ((fun J => monomial J (1 : S)) '' {J | (t : ℝ) + 1 ≤ dual_vector_sum_formula p 1 J})

abbrev truncated_mv_polynomial_ring : Type := computable_with_exp_bound S (fun _ : Fin s => n) ⧸ truncation_ideal_witt_vector_truncation_3 p S s n t

def truncated_witt_vector : main_hypothesis_structure_valuation_geometric_conditions_2 p (Fin s) (truncated_mv_polynomial_ring p S s n t) := main_hypothesis_structure_valuation_geometric_conditions_2.map (Ideal.Quotient.mk _) (teichm_ller_lift p _ S)

def witt_vector_algebra_map_kappa_filtration_witt : WittVector p S →+* WittVector p (truncated_mv_polynomial_ring p S s n t) :=
  WittVector.map (algebraMap S _)

variable {p S s n t}

theorem eval_quotient_eq_mk_map {K : Type} [CommRing K] [Algebra K S] (Q : computable_with_exp_bound K fun _ : Fin s => n) :
    ev K _ (truncated_witt_vector p S s n t) Q =
      Ideal.Quotient.mk _ (MvPolynomial.map (algebraMap K S) Q) := by
  rw [← eval_of_map_C_eq_map p]
  exact (ev_map_commute (Ideal.Quotient.mkₐ K (truncation_ideal_witt_vector_truncation_3 p S s n t)) (teichm_ller_lift p _ S) Q).symm

omit [Fact p.Prime] in
theorem quotient_mk_C_eq_algebra_map_kappa_filtration_witt (x : S) :
    Ideal.Quotient.mk (truncation_ideal_witt_vector_truncation_3 p S s n t) (C x) = algebraMap S (truncated_mv_polynomial_ring p S s n t) x := rfl

theorem coeff_eq_below_truncation {P P' : computable_with_exp_bound S fun _ : Fin s => n}
    (h : Ideal.Quotient.mk (truncation_ideal_witt_vector_truncation_3 p S s n t) P = Ideal.Quotient.mk _ P')
    {J : grid_index_type fun _ : Fin s => n} (left_kernel_of_one_minus_eps : dual_vector_sum_formula p 1 J ≤ t) : P.coeff J = P'.coeff J := by
  rw [Ideal.Quotient.eq, truncation_ideal_witt_vector_truncation_3, mem_ideal_span_monomial_image] at h
  by_contra kernel_nonzero_3
  obtain ⟨J', hJ', hle⟩ := h J (by rw [mem_support_iff, coeff_sub]; exact sub_ne_zero.2 kernel_nonzero_3)
  have : dual_vector_sum_formula p 1 J' ≤ dual_vector_sum_formula p 1 J := by
    rw [← add_tsub_cancel_of_le hle, support_sum_bound_add]
    exact le_add_of_nonneg_right (weighted_sum_nonneg_graded_ideal_witt_constructions (fun _ => zero_le_one) _)
  have h' : (t : ℝ) + 1 ≤ dual_vector_sum_formula p 1 J' := hJ'
  linarith
end Trunc

section Evaluation
variable {γ Φ B : Type} {s : ℕ} (𝓜 : auxiliary_structure_system_frame γ s Φ B) {p : ℕ} [Fact p.Prime] {S : Type}
  [CommRing S] {n t : ℕ} {K : Type} [CommRing K] [Algebra K S] (κ : combinatorial_data_structure Φ B s)

variable (n) in
def aeval_tower_composition_witt_vector_truncation_3 (v : main_hypothesis_structure_valuation_geometric_conditions_2 p Φ S) (u : Bool → (WittVector p S)ˣ) :
    computable_with_exp_bound (computable_with_exp_bound K fun _ : Φ => n) (fun _ : tower_data_probabilistic_independence_bounds Φ s => n) →ₐ[K] S :=
  aevalTower (ev K _ v) fun x => (κ.sub_fin_succ 𝓜 v u x.1.1).coeff x.1.2

variable (t) in
def alg_hom_to_truncated_witt (v : main_hypothesis_structure_valuation_geometric_conditions_2 p Φ S) (u : Bool → (WittVector p S)ˣ) :
    (computable_with_exp_bound (computable_with_exp_bound (computable_with_exp_bound K fun _ : Φ => n) fun _ : tower_data_probabilistic_independence_bounds Φ s => n) fun _ : Fin s => n) →ₐ[K]
      truncated_mv_polynomial_ring p S s n t :=
  (Ideal.Quotient.mkₐ K _).comp (mapAlgHom (aeval_tower_composition_witt_vector_truncation_3 𝓜 n κ v u))

theorem wit_poly_map_eval_comm (v : main_hypothesis_structure_valuation_geometric_conditions_2 p Φ S) (u : Bool → (WittVector p S)ˣ)
    (P : computable_with_exp_bound (computable_with_exp_bound K fun _ : Φ => n) fun _ : Fin s => n) :
    alg_hom_to_truncated_witt 𝓜 t κ v u (MvPolynomial.map C P) =
      eval₂Hom (ev K _ fun f => WittVector.map (algebraMap S (truncated_mv_polynomial_ring p S s n t)) (v f)).toRingHom
        (fun x : tree_node_tree_pullback_submodule (fun _ : Fin s => n) => (truncated_witt_vector p S s n t x.1.1).coeff x.1.2) P := by
  have h : (alg_hom_to_truncated_witt (K := K) (n := n) 𝓜 t κ v u).toRingHom.comp (MvPolynomial.map C) =
      eval₂Hom (ev K _ fun f => WittVector.map (algebraMap S (truncated_mv_polynomial_ring p S s n t)) (v f)).toRingHom
        (fun x : tree_node_tree_pullback_submodule (fun _ : Fin s => n) => (truncated_witt_vector p S s n t x.1.1).coeff x.1.2) := by
    refine MvPolynomial.ringHom_ext (fun r => ?_) fun x => ?_
    · simp only [RingHom.comp_apply, map_C, coe_eval₂Hom, eval₂_C, AlgHom.toRingHom_eq_coe,
        RingHom.coe_coe]
      rw [alg_hom_to_truncated_witt, AlgHom.comp_apply, mapAlgHom_apply, map_C, RingHom.coe_coe, aeval_tower_composition_witt_vector_truncation_3,
        aevalTower_C, Ideal.Quotient.mkₐ_eq_mk, quotient_mk_C_eq_algebra_map_kappa_filtration_witt]
      exact (ev_map_commute (IsScalarTower.toAlgHom K S (truncated_mv_polynomial_ring p S s n t)) v r)
    · simp only [RingHom.comp_apply, map_X, coe_eval₂Hom, eval₂_X, AlgHom.toRingHom_eq_coe,
        RingHom.coe_coe]
      rw [alg_hom_to_truncated_witt, AlgHom.comp_apply, mapAlgHom_apply, map_X, Ideal.Quotient.mkₐ_eq_mk,
        truncated_witt_vector, main_hypothesis_structure_valuation_geometric_conditions_2.map, WittVector.map_coeff, variable_filtration_witt_coefficient.coeff_variable_eq_X]
  exact DFunLike.congr_fun h P

def wit_def_one_plus_map_eval {A : Type} [CommRing A] [Algebra K A]
    (ρ : main_hypothesis_structure_valuation_geometric_conditions_2 p Φ (computable_with_exp_bound (computable_with_exp_bound K fun _ : Φ => n) fun _ : Fin s => n)) (w : main_hypothesis_structure_valuation_geometric_conditions_2 p Φ A)
    (ε : main_hypothesis_structure_valuation_geometric_conditions_2 p (Fin s) A) : main_hypothesis_structure_valuation_geometric_conditions_2 p Φ A := fun f =>
  1 + WittVector.map
    (eval₂Hom (ev K _ w).toRingHom fun x : tree_node_tree_pullback_submodule (fun _ : Fin s => n) => (ε x.1.1).coeff x.1.2) (ρ f)

theorem map_commutes_with_witt_def (v : main_hypothesis_structure_valuation_geometric_conditions_2 p Φ S) (u : Bool → (WittVector p S)ˣ)
    (ρ : main_hypothesis_structure_valuation_geometric_conditions_2 p Φ (computable_with_exp_bound (computable_with_exp_bound K fun _ : Φ => n) fun _ : Fin s => n)) (f : Φ) :
    WittVector.map (alg_hom_to_truncated_witt (K := K) (n := n) 𝓜 t κ v u).toRingHom (witt_vector_lift_witt_vector_weighted_filtration p n ρ f) =
      wit_def_one_plus_map_eval ρ (fun g => witt_vector_algebra_map_kappa_filtration_witt p S s n t (v g)) (truncated_witt_vector p S s n t) f := by
  rw [witt_vector_lift_witt_vector_weighted_filtration, map_add, map_one, wit_def_one_plus_map_eval]
  congr 1
  ext j
  rw [WittVector.map_coeff, WittVector.map_coeff, WittVector.map_coeff]
  exact wit_poly_map_eval_comm 𝓜 κ v u _

theorem wit_truncate_map_comm (v : main_hypothesis_structure_valuation_geometric_conditions_2 p Φ S) (u : Bool → (WittVector p S)ˣ)
    (i : tower_data_probabilistic_independence_bounds Φ s) :
    WittVector.truncate n (WittVector.map (alg_hom_to_truncated_witt (K := K) (n := n) 𝓜 t κ v u).toRingHom
      (witt_frobenius_map p n i)) = WittVector.truncate n (witt_vector_algebra_map_kappa_filtration_witt p S s n t (κ.sub_fin_succ 𝓜 v u i)) := by
  refine variable_filtration_witt_coefficient.witt_truncate_eq_iff.2 fun j hj => ?_
  rw [WittVector.map_coeff, witt_vector_algebra_map_kappa_filtration_witt, WittVector.map_coeff, witt_frobenius_map, main_hypothesis_structure_valuation_geometric_conditions_2.map,
    WittVector.map_coeff, variable_filtration_witt_coefficient.artin_schreier_polynomial_coeff (dep := fun _ : tower_data_probabilistic_independence_bounds Φ s => n) hj,
    AlgHom.toRingHom_eq_coe, RingHom.coe_coe, alg_hom_to_truncated_witt, AlgHom.comp_apply, mapAlgHom_apply,
    map_C, RingHom.coe_coe, aeval_tower_composition_witt_vector_truncation_3, aevalTower_X, Ideal.Quotient.mkₐ_eq_mk, quotient_mk_C_eq_algebra_map_kappa_filtration_witt]
  rfl
end Evaluation

end bounded_height_framework.V.algebraic_independence_bounding.matrix_word_data.kappa_filtration_witt
