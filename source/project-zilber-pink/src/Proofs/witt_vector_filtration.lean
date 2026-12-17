module
public import Proofs.weight_rename_bounds

@[expose] public section

noncomputable section
namespace entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions.paulson_type_abbreviation
open MvPolynomial valuation_weight_filtration

variable {p : ℕ} [Fact p.Prime] {d n : ℕ}

section teichmuller_lift_valuation_subring_residue_3
variable {S S' : Type} [CommRing S] [CommRing S'] {Φ : step_function_structure_entropy_decomposition_determinant S} {m : ℕ} {σ : Type}

theorem filtration_at_zero (c : ℤ) : coeff_in_filter_scaled Φ 0 m (c : WittVector p S) := by
  induction c using Int.induction_on with
  | zero => simpa using coeff_in_filter_scaled.integrable_zero_2
  | succ k ih => simpa using ih.add coeff_in_filter_scaled.one_2
  | pred k ih => simpa [sub_eq_add_neg] using ih.add coeff_in_filter_scaled.one_2.neg_2

theorem filtration_multivar_poly_eval (hm : Monotone Φ.F) {u : σ → WittVector p S} {γ : ℤ} (hγ : 0 ≤ γ)
    (hu : ∀ i, coeff_in_filter_scaled Φ γ m (u i)) {P : MvPolynomial σ ℤ} {e₀ : ℕ} (hP : P.totalDegree ≤ e₀) :
    coeff_in_filter_scaled Φ (e₀ * γ) m (aeval u P) := by
  classical
  rw [P.as_sum, map_sum]
  refine coeff_in_filter_scaled.height_sum_le_bounded_arithmetic_instances_3 fun a ha => ?_
  have key (s : Finset σ) : coeff_in_filter_scaled Φ ((∑ i ∈ s, a i : ℕ) * γ) m (∏ i ∈ s, u i ^ a i) := by
    refine Finset.induction_on s (by simpa using coeff_in_filter_scaled.one_2) fun i s hi ih => ?_
    rw [Finset.prod_insert hi, Finset.sum_insert hi, Nat.cast_add, add_mul]
    exact ((hu i).pow _).mul ih
  rw [aeval_monomial, algebraMap_int_eq, eq_intCast, Finsupp.prod]
  exact ((filtration_at_zero _).mul (key _)).mono hm <| (zero_add _).trans_le <|
    mul_le_mul_of_nonneg_right (by exact_mod_cast (le_totalDegree ha).trans hP) hγ

theorem filtration_poly_diff_bound (hm : Monotone Φ.F) {u c : σ → WittVector p S} {γ : ℤ} (hγ : γ ≤ 0)
    (hc : ∀ i, coeff_in_filter_scaled Φ 0 m (c i)) (hu : ∀ i, coeff_in_filter_scaled Φ γ m (u i - c i)) (P : MvPolynomial σ ℤ) :
    coeff_in_filter_scaled Φ γ m (aeval u P - aeval c P) := by
  have hu0 (i : σ) : coeff_in_filter_scaled Φ 0 m (u i) := by simpa using ((hu i).mono hm hγ).add (hc i)
  induction P using MvPolynomial.induction_on with
  | C a => simpa using coeff_in_filter_scaled.integrable_zero_2
  | add P Q hP hQ => simpa only [map_add, add_sub_add_comm] using hP.add hQ
  | mul_X P i hP =>
    have next_witness := (filtration_multivar_poly_eval hm le_rfl hc (le_refl P.totalDegree)).of_equality (mul_zero _)
    have h := ((hP.mul (hu0 i)).of_equality (add_zero γ)).add ((next_witness.mul (hu i)).of_equality (zero_add γ))
    convert h using 1
    simp only [map_mul, aeval_X]; ring

theorem aeval_ring_homomorphism_commute {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (u : σ → A)
    (P : MvPolynomial σ ℤ) :
    f (aeval u P) = aeval (fun i => f (u i)) P := by
  rw [aeval_def, aeval_def, eval₂_comp_left,
    Subsingleton.elim (f.comp (algebraMap ℤ A)) (algebraMap ℤ B)]
  rfl

theorem aeval_of_integer_witt_vector (z : σ → ℤ) (P : MvPolynomial σ ℤ) :
    aeval (int_to_witt_vector p S z) P = ((eval z P : ℤ) : WittVector p S) := by
  rw [← eq_intCast (Int.castRingHom (WittVector p S)), ← aeval_eq_eval, aeval_ring_homomorphism_commute]
  rfl

theorem frobenius_on_integer_witt_vector {ι : Type} (k : ι → ℕ) (z : ι → ℤ) : triplet_structure.main_conclusion_under_induction k (int_to_witt_vector p S z) = int_to_witt_vector p S z :=
  funext fun l => Function.iterate_fixed (map_intCast _ (z l)) (k l)

theorem frobenius_additive_frobenius_twist_weight_rename_3 {ι : Type} (k : ι → ℕ) (x y : triplet_structure p ι S) :
    triplet_structure.main_conclusion_under_induction k (x - y) = triplet_structure.main_conclusion_under_induction k x - triplet_structure.main_conclusion_under_induction k y :=
  funext fun l => iterate_map_sub _ (k l) (x l) (y l)

theorem multi_frobenius_coeff_char_p [CharP S p] {ι : Type} (k : ι → ℕ) (x : triplet_structure p ι S) (l : ι) (j : ℕ) :
    (triplet_structure.main_conclusion_under_induction k x l).coeff j = (x l).coeff j ^ p ^ k l :=
  WittVector.iterate_frobenius_coeff (x l) (k l) j

theorem frobenius_coeff_filtration_bound [CharP S p] {ι : Type} (k : ι → ℕ) (x : triplet_structure p ι S) (l : ι) {γ : ℤ}
    (h : coeff_in_filter_scaled Φ γ m (x l)) {j : ℕ} (hj : j ≤ m) :
    (triplet_structure.main_conclusion_under_induction k x l).coeff j ∈ Φ.F (γ * (p : ℤ) ^ k l * (p : ℤ) ^ j) := by
  rw [multi_frobenius_coeff_char_p, show γ * (p : ℤ) ^ k l * (p : ℤ) ^ j = ((p ^ k l : ℕ) : ℤ) * (γ * (p : ℤ) ^ j) by
    push_cast; ring]
  exact Φ.pow (h j hj) _
end teichmuller_lift_valuation_subring_residue_3

variable {K : Type} [CommRing K] {ι : Type} {dep : ι → ℕ}

variable (p n K dep) in
def evaluated_family_in_kernel (Ξ : ι → MvPolynomial (Fin d) ℤ) : triplet_structure p ι (main_hypotheses_bundle_automorphic_transfer_framework_2 K fun _ : Fin d => n) :=
  triplet_structure.main_conclusion_under_induction (fun l => n - dep l) fun l => aeval (teichm_ller_lift p (fun _ : Fin d => n) K) (Ξ l)

variable [CharP K p] {Ξ : ι → MvPolynomial (Fin d) ℤ}

theorem ev_compose_integer_eval (hn : ∀ l, dep l ≤ n) (z : Fin d → ℤ) (R : main_hypotheses_bundle_automorphic_transfer_framework_2 K dep) :
    ev K _ (int_to_witt_vector p K z) (ev K dep (evaluated_family_in_kernel p n K dep Ξ) R) =
      ev K dep (int_to_witt_vector p K fun l => eval z (Ξ l)) R := by
  have h_stabilizer_15 (l : ι) : WittVector.truncate n
      (WittVector.map (ev K (fun _ : Fin d => n) (int_to_witt_vector p K z) : _ →+* K)
        (aeval (teichm_ller_lift p (fun _ : Fin d => n) K) (Ξ l))) =
      WittVector.truncate n ((eval z (Ξ l) : ℤ) : WittVector p K) := by
    rw [aeval_ring_homomorphism_commute, aeval_ring_homomorphism_commute, ← aeval_of_integer_witt_vector, aeval_ring_homomorphism_commute]
    congr 2
    funext i
    exact truncate_map_ev (K := K) (dep := fun _ : Fin d => n) (int_to_witt_vector p K z) i
  rw [ev_commutes_with_alg_hom_graded_ideal_witt_constructions, ← frobenius_on_integer_witt_vector fun l => n - dep l]
  refine DFunLike.congr_fun (eval_congr_on_vars fun l => TruncatedWittVector.ext fun j => ?_) R
  have hj := congrArg (TruncatedWittVector.coeff ⟨j, j.2.trans_le (hn l)⟩) (h_stabilizer_15 l)
  simp only [WittVector.coeff_truncate, WittVector.map_coeff, int_to_witt_vector] at hj
  simp only [WittVector.coeff_truncate, evaluated_family_in_kernel, triplet_structure.map, WittVector.map_coeff, multi_frobenius_coeff_char_p, map_pow,
    int_to_witt_vector, hj]

variable [Fintype ι] [DecidableEq ι]

omit [CharP K p] in
theorem weighted_sum_times_p_identity (hn : ∀ l, dep l ≤ n) (a : spanning_communicator_condition dep) :
    ((∑ l, (p : ℤ) ^ (n - dep l) * (iterated_power_tower_bounded_height_finiteness p a l : ℤ) : ℤ) : ℝ) * p = degree_2 p 1 a * (p : ℝ) ^ n := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  rw [weight_one_eval_formula]
  push_cast
  simp only [Finset.sum_mul, Pi.one_apply, one_mul]
  exact Finset.sum_congr rfl fun l _ => by rw [pow_sub₀ _ hp (hn l)]; field_simp

theorem finsupp_weight_times_p_identity (a : spanning_communicator_condition fun _ : Fin d => n) :
    ((Finsupp.weight (indicator_nonneg_real p n Finset.univ) a : ℕ) : ℝ) * p = degree_2 p 1 a * (p : ℝ) ^ n := by
  simpa [univ_eq_one] using
    weight_function_finsupp_weight (p := p) (dep := fun _ : Fin d => n) (fun _ => le_rfl) Finset.univ a

theorem ev_filtration_bound (hn : ∀ l, dep l ≤ n) {e₀ : ℕ} (h_stabilizer_15 : ∀ l, (Ξ l).totalDegree ≤ e₀) {N : ℝ}
    {R : main_hypotheses_bundle_automorphic_transfer_framework_2 K dep} (hR : R ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 N) :
    ev K dep (evaluated_family_in_kernel p n K dep Ξ) R ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 (e₀ * N) := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hm : Monotone (graded_ideal_generator p (fun _ : Fin d => n) K n Finset.univ).F := weighted_flag_monotone _
  have hw (j : ℕ) (i : Fin d) : coeff_in_filter_scaled (graded_ideal_generator p (fun _ : Fin d => n) K n Finset.univ) 1 j
      (teichm_ller_lift p (fun _ : Fin d => n) K i) := by
    simpa using valuation_on_basis_polynomial (p := p) (K := K) (dep := fun _ : Fin d => n) (n := n) Finset.univ i j
  have hΦ : ev K dep (evaluated_family_in_kernel p n K dep Ξ) R ∈
      (graded_ideal_generator p (fun _ : Fin d => n) K n Finset.univ).F ⌊e₀ * N * (p : ℝ) ^ n / p⌋ := by
    refine evaluation_in_valuation_filtration _ hm (fun c => constant_in_flag_zero _ c)
      (g := fun l => e₀ * 1 * (p : ℤ) ^ (n - dep l))
      (fun l j _ => frobenius_coeff_filtration_bound (fun l => n - dep l) (fun l => aeval (teichm_ller_lift p _ K) (Ξ l)) l
        (filtration_multivar_poly_eval hm zero_le_one (hw j) (h_stabilizer_15 l)) le_rfl) fun a ha => ?_
    have e : ((∑ l, (e₀ : ℤ) * 1 * (p : ℤ) ^ (n - dep l) * (iterated_power_tower_bounded_height_finiteness p a l : ℤ) : ℤ) : ℝ) * p =
        e₀ * (degree_2 p 1 a * (p : ℝ) ^ n) := by
      rw [← weighted_sum_times_p_identity hn a]; push_cast
      simp only [Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [Int.le_floor, le_div_iff₀ hp, e, mul_assoc]
    gcongr
    exact mem_closed_sublevel_iff.1 hR a ha
  refine mem_closed_sublevel_iff.2 fun a ha => ?_
  have h1 := weight_filtration_mem_iff.1 hΦ a ha
  rw [finsupp_weight_coe_int_valuation_weight_filtration, Int.le_floor, le_div_iff₀ hp, Int.cast_natCast, finsupp_weight_times_p_identity] at h1
  exact le_of_mul_le_mul_right h1 (by positivity)

theorem ev_ball_membership (hn : ∀ l, dep l ≤ n) (ω : Fin d → ℤ) {θ : ℝ} {R : main_hypotheses_bundle_automorphic_transfer_framework_2 K dep}
    (hR : R ∈ comap_submodule_graded_ideal_witt_constructions dep K (int_to_witt_vector p K fun l => eval ω (Ξ l)) 1 θ) :
    ev K dep (evaluated_family_in_kernel p n K dep Ξ) R ∈ comap_submodule_graded_ideal_witt_constructions _ K (int_to_witt_vector p K ω) 1 θ := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  set Φ := weighted_ideal_valuation (fun _ : Fin d => n) K n Finset.univ (int_to_witt_vector p K ω) with hΦ
  have hm : Monotone Φ.F := fun x y hxy Q hQ => weighted_flag_monotone _ hxy hQ
  have hK (c : K) : algebraMap K _ c ∈ Φ.F 0 := by
    change transpose_2 _ K (int_to_witt_vector p K ω) (algebraMap K _ c) ∈ (weight_filtration_valuation_weight_filtration K _).F 0
    rw [AlgHom.commutes]; exact constant_in_flag_zero _ c
  set η : triplet_structure p ι (main_hypotheses_bundle_automorphic_transfer_framework_2 K fun _ : Fin d => n) := triplet_structure.main_conclusion_under_induction (fun l => n - dep l)
    ((fun l => aeval (teichm_ller_lift p (fun _ : Fin d => n) K) (Ξ l)) - int_to_witt_vector p _ fun l => eval ω (Ξ l))
    with hη
  have e : evaluated_family_in_kernel p n K dep Ξ = triplet_structure.map (algebraMap K _) (int_to_witt_vector p K fun l => eval ω (Ξ l)) + η := by
    rw [evaluated_family_in_kernel, hη, frobenius_additive_frobenius_twist_weight_rename_3, frobenius_on_integer_witt_vector, triplet_structure.map_teichmuller_2, add_sub_cancel]
  have h : ev K dep η (transpose_2 dep K (int_to_witt_vector p K fun l => eval ω (Ξ l)) R) ∈
      Φ.F (-(⌊θ * (p : ℝ) ^ n / p⌋ + 1)) := by
    refine evaluation_in_valuation_filtration Φ hm hK (g := fun l => -1 * (p : ℤ) ^ (n - dep l)) (fun l j hj => ?_)
      fun a ha => ?_
    · rw [hη]
      refine frobenius_coeff_filtration_bound (fun l => n - dep l) _ l ?_ le_rfl
      rw [Pi.sub_apply, int_to_witt_vector, ← aeval_of_integer_witt_vector]
      refine filtration_poly_diff_bound hm (by norm_num) (fun i => filtration_at_zero _) (fun i => ?_) _
      have hi := valuation_on_residual_polynomial (p := p) (K := K) (dep := fun _ : Fin d => n) (n := n)
        Finset.univ (int_to_witt_vector p K ω) i (hj.trans_le (hn l))
      rwa [triplet_structure.map_teichmuller_2, ite_eq_left (Finset.mem_univ i), Nat.sub_self, pow_zero] at hi
    · simp only [neg_mul, one_mul, Finset.sum_neg_distrib, neg_le_neg_iff]
      rw [Int.add_one_le_iff, Int.floor_lt, div_lt_iff₀ hp, weighted_sum_times_p_identity hn]
      gcongr
      exact mem_open_superlevel_iff.1 hR a ha
  rw [artin_hasse_schubert_evaluation, ← e] at h
  refine mem_open_superlevel_iff.2 fun a ha => ?_
  have h1 := weight_filtration_mem_iff.1 h a ha
  have h2 : Finsupp.weight (fun v => -(indicator_nonneg_real p n Finset.univ v : ℤ)) a =
      -((Finsupp.weight (indicator_nonneg_real p n Finset.univ) a : ℕ) : ℤ) := by
    rw [← finsupp_weight_coe_int_valuation_weight_filtration]; simp [Finsupp.weight_apply, Finsupp.sum]
  rw [h2, neg_le_neg_iff, Int.add_one_le_iff, Int.floor_lt, div_lt_iff₀ hp, Int.cast_natCast,
    finsupp_weight_times_p_identity] at h1
  exact lt_of_mul_lt_mul_right h1 (by positivity)

end entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions.paulson_type_abbreviation
