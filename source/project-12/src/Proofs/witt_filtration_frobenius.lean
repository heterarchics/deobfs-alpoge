module
public import Proofs.witt_vector_embedding_bounds

@[expose] public section

noncomputable section
namespace entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions.frobenius_twist_weight_rename
open MvPolynomial valuation_weight_filtration

variable {p : ℕ} [Fact p.Prime] {d n : ℕ}

section lifted_filtration_polynomial_filtration
variable {S S' : Type} [CommRing S] [CommRing S'] {Φ : step_function_structure_entropy_decomposition_determinant S} {m : ℕ} {σ : Type}

theorem phantom_id_degree_zero (c : ℤ) : coeff_in_filter_scaled Φ 0 m (c : WittVector p S) := fun j _ => by
  rw [← map_intCast (WittVector.map (p := p) (Int.castRingHom S)), WittVector.map_coeff, zero_mul]
  exact Φ.valuation_int_cast _

theorem filtration_aeval_bound (hm : Monotone Φ.F) {u : σ → WittVector p S} {γ : ℤ} (hγ : 0 ≤ γ) (hu : ∀ i, coeff_in_filter_scaled Φ γ m (u i))
    {P : MvPolynomial σ ℤ} {e₀ : ℕ} (hP : P.totalDegree ≤ e₀) : coeff_in_filter_scaled Φ (e₀ * γ) m (aeval u P) := by
  rw [aeval_def, eval₂_eq]
  refine coeff_in_filter_scaled.derivation_finite_sum_bound fun a ha => ?_
  have H_product_rule : ∀ s : Finset σ, coeff_in_filter_scaled Φ (((∑ i ∈ s, a i : ℕ) : ℤ) * γ) m (∏ i ∈ s, u i ^ a i) := by
    classical
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using coeff_in_filter_scaled.one_2
    | insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.prod_insert hi]
      exact (((hu i).pow (a i)).mul ih).approx_eq_gamma (by push_cast; ring)
  refine ((phantom_id_degree_zero _).mul (H_product_rule a.support)).mono hm ?_
  rw [zero_add]
  have h : ∑ i ∈ a.support, a i ≤ e₀ := (le_totalDegree ha).trans hP
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast h) hγ

theorem filtration_aeval_difference (hm : Monotone Φ.F) {u c : σ → WittVector p S} {γ : ℤ} (hγ : γ ≤ 0)
    (hc : ∀ i, coeff_in_filter_scaled Φ 0 m (c i)) (hu : ∀ i, coeff_in_filter_scaled Φ γ m (u i - c i)) (P : MvPolynomial σ ℤ) :
    coeff_in_filter_scaled Φ γ m (aeval u P - aeval c P) := by
  have hu0 : ∀ i, coeff_in_filter_scaled Φ 0 m (u i) := fun i => by
    simpa using ((hu i).mono hm hγ).add (hc i)
  induction P using MvPolynomial.induction_on with
  | C a => simpa using coeff_in_filter_scaled.zero_2
  | add P Q hP hQ =>
    have e : aeval u (P + Q) - aeval c (P + Q) = (aeval u P - aeval c P) + (aeval u Q - aeval c Q) := by
      rw [map_add, map_add]; ring
    rw [e]
    exact hP.add hQ
  | mul_X P i hP =>
    have e : aeval u (P * X i) - aeval c (P * X i) =
        (aeval u P - aeval c P) * u i + aeval c P * (u i - c i) := by
      rw [map_mul, map_mul, aeval_X, aeval_X]; ring
    have next_witness : coeff_in_filter_scaled Φ 0 m (aeval c P) := by simpa using filtration_aeval_bound hm le_rfl hc (le_refl P.totalDegree)
    rw [e]
    exact ((hP.mul (hu0 i)).approx_eq_gamma (add_zero γ)).add ((next_witness.mul (hu i)).approx_eq_gamma (zero_add γ))

theorem ring_hom_comm_aeval {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (u : σ → A) (P : MvPolynomial σ ℤ) :
    f (aeval u P) = aeval (fun i => f (u i)) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add P Q hP hQ => simp only [map_add, hP, hQ]
  | mul_X P i hP => simp only [map_mul, hP, aeval_X]

theorem aeval_of_integer_embedding (z : σ → ℤ) (P : MvPolynomial σ ℤ) :
    aeval (int_to_witt_vector p S z) P = ((eval z P : ℤ) : WittVector p S) := by
  have := ring_hom_comm_aeval (Int.castRingHom (WittVector p S)) z P
  rw [aeval_eq_eval] at this
  exact this.symm

theorem frobenius_on_integer_embedding {ι : Type} (k : ι → ℕ) (z : ι → ℤ) : main_hypothesis_structure_valuation_geometric_conditions_2.iterated_frobenius k (int_to_witt_vector p S z) = int_to_witt_vector p S z := by
  funext l
  exact Function.iterate_fixed (map_intCast _ _) _

theorem frobenius_additive_frobenius_twist_weight_rename_2 {ι : Type} (k : ι → ℕ) (x y : main_hypothesis_structure_valuation_geometric_conditions_2 p ι S) : main_hypothesis_structure_valuation_geometric_conditions_2.iterated_frobenius k (x - y) = main_hypothesis_structure_valuation_geometric_conditions_2.iterated_frobenius k x - main_hypothesis_structure_valuation_geometric_conditions_2.iterated_frobenius k y := by
  funext l
  exact iterate_map_sub _ _ _ _

theorem multi_witt_frobenius_coeff [CharP S p] {ι : Type} (k : ι → ℕ) (x : main_hypothesis_structure_valuation_geometric_conditions_2 p ι S) (l : ι) (j : ℕ) :
    (main_hypothesis_structure_valuation_geometric_conditions_2.iterated_frobenius k x l).coeff j = (x l).coeff j ^ p ^ k l :=
  WittVector.iterate_frobenius_coeff _ _ _

theorem frobenius_coeff_filtration_frobenius_twist_weight_rename [CharP S p] {ι : Type} (k : ι → ℕ) (x : main_hypothesis_structure_valuation_geometric_conditions_2 p ι S) (l : ι) {γ : ℤ} (h : coeff_in_filter_scaled Φ γ m (x l))
    {j : ℕ} (hj : j ≤ m) : (main_hypothesis_structure_valuation_geometric_conditions_2.iterated_frobenius k x l).coeff j ∈ Φ.F (γ * (p : ℤ) ^ k l * (p : ℤ) ^ j) := by
  rw [multi_witt_frobenius_coeff]
  convert Φ.pow (h j hj) (p ^ k l) using 2
  push_cast
  ring
end lifted_filtration_polynomial_filtration

variable {K : Type} [CommRing K] {ι : Type} {dep : ι → ℕ}

variable (p n K dep) in
def frobenius_twist_def (Ξ : ι → MvPolynomial (Fin d) ℤ) : main_hypothesis_structure_valuation_geometric_conditions_2 p ι (computable_with_exp_bound K fun _ : Fin d => n) :=
  main_hypothesis_structure_valuation_geometric_conditions_2.iterated_frobenius (fun l => n - dep l) fun l => aeval (teichm_ller_lift p (fun _ : Fin d => n) K) (Ξ l)

variable [CharP K p] {Ξ : ι → MvPolynomial (Fin d) ℤ}

theorem ev_of_frobenius_twist (hn : ∀ l, dep l ≤ n) (z : Fin d → ℤ) (R : computable_with_exp_bound K dep) :
    ev K _ (int_to_witt_vector p K z) (ev K dep (frobenius_twist_def p n K dep Ξ) R) = ev K dep (int_to_witt_vector p K fun l => eval z (Ξ l)) R := by
  rw [ev_map_commute, ← frobenius_on_integer_embedding fun l => n - dep l]
  refine DFunLike.congr_fun (ev_truncate_congruence fun l => TruncatedWittVector.ext fun j => ?_) R
  have key : WittVector.truncate n (WittVector.map (ev K (fun _ : Fin d => n) (int_to_witt_vector p K z) : _ →+* K)
      (aeval (teichm_ller_lift p (fun _ : Fin d => n) K) (Ξ l))) = WittVector.truncate n (int_to_witt_vector p K (fun l => eval z (Ξ l)) l) := by
    rw [int_to_witt_vector, ← aeval_of_integer_embedding, ring_hom_comm_aeval, ring_hom_comm_aeval, ring_hom_comm_aeval]
    congr 2
    funext i
    exact truncate_map_ev_teichmuller (K := K) (dep := fun _ : Fin d => n) (int_to_witt_vector p K z) i
  have hj := congrArg (TruncatedWittVector.coeff ⟨j, j.2.trans_le (hn l)⟩) key
  simp only [WittVector.coeff_truncate, WittVector.map_coeff] at hj
  rw [WittVector.coeff_truncate, WittVector.coeff_truncate, multi_witt_frobenius_coeff, main_hypothesis_structure_valuation_geometric_conditions_2.map, WittVector.map_coeff, frobenius_twist_def,
    multi_witt_frobenius_coeff, map_pow, hj]

variable [Fintype ι] [DecidableEq ι]

omit [CharP K p] in
theorem weight_times_p_identity (hn : ∀ l, dep l ≤ n) (a : grid_index_type dep) :
    ((∑ l, (p : ℤ) ^ (n - dep l) * (level_weight p a l : ℤ) : ℤ) : ℝ) * p = dual_vector_sum_formula p 1 a * (p : ℝ) ^ n := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  rw [weighted_sum_fintype_formula]
  push_cast
  rw [Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [pow_sub₀ _ hp (hn l), Pi.one_apply]
  field_simp

theorem uniform_weight_times_p_identity (a : grid_index_type fun _ : Fin d => n) :
    ((Finsupp.weight (indicator_nonneg_real p n Finset.univ) a : ℕ) : ℝ) * p = dual_vector_sum_formula p 1 a * (p : ℝ) ^ n := by
  rw [← weight_univ_eq_one]
  exact weight_finsupp_identity (fun _ => le_rfl) _ a

theorem evaluation_filtration_bound_frobenius_twist_weight_rename (hn : ∀ l, dep l ≤ n) {e₀ : ℕ} (h_stabilizer : ∀ l, (Ξ l).totalDegree ≤ e₀) {N : ℝ} {R : computable_with_exp_bound K dep}
    (hR : R ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 N) : ev K dep (frobenius_twist_def p n K dep Ξ) R ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 (e₀ * N) := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hm : Monotone (graded_ideal_generator p (fun _ : Fin d => n) K n Finset.univ).F := weight_filtration_monotone _
  have h : ev K dep (frobenius_twist_def p n K dep Ξ) R ∈
      (graded_ideal_generator p (fun _ : Fin d => n) K n Finset.univ).F ⌊e₀ * N * (p : ℝ) ^ n / p⌋ := by
    refine filtration_bound_from_coefficients _ hm (fun c => constant_in_weight_filtration_zero _ c) (g := fun l => e₀ * 1 * (p : ℤ) ^ (n - dep l))
      (fun l j _ => ?_) fun a ha => ?_
    · refine frobenius_coeff_filtration_frobenius_twist_weight_rename (fun l => n - dep l) (fun l => aeval (teichm_ller_lift p (fun _ : Fin d => n) K) (Ξ l)) l
        (filtration_aeval_bound hm zero_le_one (fun i => ?_) (h_stabilizer l)) (le_refl j)
      simpa using graded_ideal_coefficient_property (p := p) (K := K) (dep := fun _ : Fin d => n) (n := n) Finset.univ i j
    · rw [Int.le_floor, le_div_iff₀ hp]
      simp only [mul_one, mul_assoc]
      rw [← Finset.mul_sum, Int.cast_mul, mul_assoc, weight_times_p_identity hn, Int.cast_natCast]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (mem_closed_sublevel_iff.1 hR a ha) (by positivity))
        (Nat.cast_nonneg _)
  refine mem_closed_sublevel_iff.2 fun a ha => ?_
  have h1 := weight_filtration_mem_iff.1 h a ha
  rw [weight_nat_to_int_cast, Int.le_floor, le_div_iff₀ hp, Int.cast_natCast, uniform_weight_times_p_identity] at h1
  exact le_of_mul_le_mul_right h1 (by positivity)

theorem eval_preserves_membership_under_dep_bound (hn : ∀ l, dep l ≤ n) (ω : Fin d → ℤ) {θ : ℝ} {R : computable_with_exp_bound K dep}
    (hR : R ∈ comap_submodule_graded_ideal_witt_constructions dep K (int_to_witt_vector p K fun l => eval ω (Ξ l)) 1 θ) :
    ev K dep (frobenius_twist_def p n K dep Ξ) R ∈ comap_submodule_graded_ideal_witt_constructions _ K (int_to_witt_vector p K ω) 1 θ := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  set Φ := twisted_ideal_by_witt_vector (fun _ : Fin d => n) K n Finset.univ (int_to_witt_vector p K ω) with hΦ
  have hm : Monotone Φ.F := fun x y hxy Q hQ => weight_filtration_monotone _ hxy hQ
  have hK : ∀ c : K, algebraMap K _ c ∈ Φ.F 0 := fun c => by
    change alg_ev_map _ K (int_to_witt_vector p K ω) (algebraMap K _ c) ∈ (weight_filtration_valuation_weight_filtration K _).F 0
    rw [AlgHom.commutes]
    exact constant_in_weight_filtration_zero _ c
  set η : main_hypothesis_structure_valuation_geometric_conditions_2 p ι (computable_with_exp_bound K fun _ : Fin d => n) := main_hypothesis_structure_valuation_geometric_conditions_2.iterated_frobenius (fun l => n - dep l)
    ((fun l => aeval (teichm_ller_lift p (fun _ : Fin d => n) K) (Ξ l)) - int_to_witt_vector p _ fun l => eval ω (Ξ l)) with hη
  have e : frobenius_twist_def p n K dep Ξ = main_hypothesis_structure_valuation_geometric_conditions_2.map (algebraMap K _) (int_to_witt_vector p K fun l => eval ω (Ξ l)) + η := by
    rw [hη, frobenius_additive_frobenius_twist_weight_rename_2, frobenius_on_integer_embedding, main_hypothesis_structure_valuation_geometric_conditions_2.witt_map_teichmuller_graded_ideal_witt_constructions, frobenius_twist_def, add_sub_cancel]
  have h : ev K dep η (alg_ev_map dep K (int_to_witt_vector p K fun l => eval ω (Ξ l)) R) ∈ Φ.F (-(⌊θ * (p : ℝ) ^ n / p⌋ + 1)) := by
    refine filtration_bound_from_coefficients Φ hm hK (g := fun l => -1 * (p : ℤ) ^ (n - dep l))
      (fun l j hj => ?_) fun a ha => ?_
    · rw [hη]
      refine frobenius_coeff_filtration_frobenius_twist_weight_rename (fun l => n - dep l) _ l ?_ (le_refl j)
      rw [Pi.sub_apply, int_to_witt_vector, ← aeval_of_integer_embedding]
      refine filtration_aeval_difference hm (by norm_num) (fun i => phantom_id_degree_zero _) (fun i => ?_) _
      have := coeff_neg_pow_eval (p := p) (K := K) (dep := fun _ : Fin d => n) (n := n) Finset.univ (int_to_witt_vector p K ω) i
        (hj.trans_le (hn l))
      rwa [main_hypothesis_structure_valuation_geometric_conditions_2.witt_map_teichmuller_graded_ideal_witt_constructions, ite_eq_left (Finset.mem_univ i), Nat.sub_self, pow_zero] at this
    · simp only [neg_mul, one_mul, Finset.sum_neg_distrib, neg_le_neg_iff]
      rw [Int.add_one_le_iff, Int.floor_lt, div_lt_iff₀ hp, weight_times_p_identity hn]
      exact mul_lt_mul_of_pos_right (mem_open_superlevel_iff.1 hR a ha) (by positivity)
  rw [aeval_aeval_rename, ← e] at h
  refine mem_open_superlevel_iff.2 fun a ha => ?_
  have h1 := weight_filtration_mem_iff.1 h a ha
  have h2 : Finsupp.weight (fun v => -(indicator_nonneg_real p n Finset.univ v : ℤ)) a =
      -((Finsupp.weight (indicator_nonneg_real p n Finset.univ) a : ℕ) : ℤ) := by
    rw [← weight_nat_to_int_cast]
    simp [Finsupp.weight_apply, Finsupp.sum]
  rw [h2, neg_le_neg_iff, Int.add_one_le_iff, Int.floor_lt, div_lt_iff₀ hp, Int.cast_natCast, uniform_weight_times_p_identity] at h1
  exact lt_of_mul_lt_mul_right h1 (by positivity)

end entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions.frobenius_twist_weight_rename
