module
public import Proofs.witt_vector_evaluation_2
public import Auxiliary.adjusted_weight_filtration

@[expose] public section

noncomputable section
namespace entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions.matrix_witt_frobenius_action
open MvPolynomial
open scoped Polynomial

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {m : ℕ}

omit [Fact p.Prime] [CharP K p] in
theorem ev_rename_eq_ev {d : ℕ} {S : Type} [CommRing S] [Algebra K S] (z : triplet_structure p (Fin d) S)
    (Q : main_hypotheses_bundle_automorphic_transfer_framework_2 K (fun _ : Fin d => m + 1)) :
    valuation_weight_filtration.ev K z (rename (fun v : tree_node_tree_pullback_submodule (fun _ : Fin d => m + 1) => v.1) Q) = ev K _ z Q :=
  aeval_rename _ _ _

theorem exists_rename_eq_of_supported {d : ℕ} {P : MvPolynomial (valuation_weight_filtration.V d) K}
    (hP : P ∈ supported K {v : valuation_weight_filtration.V d | v.2 ≤ m}) :
    ∃ Q : main_hypotheses_bundle_automorphic_transfer_framework_2 K (fun _ : Fin d => m + 1),
      rename (fun v : tree_node_tree_pullback_submodule (fun _ : Fin d => m + 1) => v.1) Q = P := by
  refine exists_rename_eq_of_vars_subset_range P _ Subtype.val_injective fun v boolean_component_weight => ?_
  exact ⟨⟨v, Nat.lt_succ_of_le (mem_supported.1 hP boolean_component_weight)⟩, rfl⟩

variable {k : Type} [Field k] [Algebra K k] {β : Type}
  {B' : β → Matrix (Fin 2) (Fin 2) (WittVector p K)} {μ₁ μ₂ T : ℕ}

theorem divisibility_of_eval_under_conditions {P : MvPolynomial (valuation_weight_filtration.V 2) K} (hP : valuation_weight_filtration.bounded_pole_structure B' m μ₁ μ₂ T P) (b : β)
    {B : Matrix (Fin 2) (Fin 2) (WittVector p K)} (hB : B' b * B = 1) {e : ℕ} (he : ¬ p ∣ e)
    {u u' l : WittVector p k[X]} (hu : u.coeff 0 = Polynomial.X) (hu' : (u'.coeff 0).eval 0 ≠ 0)
    (hl : (l.coeff 0).eval 0 ≠ 0) {ε : Fin 2 → WittVector p k[X]}
    (hε : ∀ i j, Polynomial.X ^ ((e + m + 1) * p ^ j) ∣ (ε i).coeff j) :
    Polynomial.X ^ (μ₁ * e - (μ₂ + 2 * T * e)) ∣
      valuation_weight_filtration.ev K (valuation_weight_filtration.multiplicative_action_instance (B' b) ![u ^ e * u', l] + ε) P := by
  rcases lt_or_ge (μ₁ * e) (μ₂ + 2 * T * e) with hM | hM
  · simp [Nat.sub_eq_zero_of_le hM.le]
  obtain ⟨Φ, hΦ, hF0, hU, eval_homogeneous_division_equivalence⟩ := valuation_weight_filtration.exists_point_mapping_to_special_set (0 : k)
  simp only [map_zero, sub_zero] at hΦ eval_homogeneous_division_equivalence
  refine eval_homogeneous_division_equivalence _ _ ?_
  haveI := charP_of_injective_algebraMap (algebraMap K (RatFunc k)).injective p
  set φ : k[X] →ₐ[K] RatFunc k := IsScalarTower.toAlgHom K k[X] (RatFunc k)
  change φ (valuation_weight_filtration.ev K _ P) ∈ _
  rw [valuation_weight_filtration.ev_commutes_with_alg_hom_graded_ideal_witt_constructions]
  set W := WittVector.map (p := p) (φ : k[X] →+* RatFunc k) with hW
  have hk (c : K) : algebraMap K (RatFunc k) c ∈ Φ.F 0 :=
    IsScalarTower.algebraMap_apply K k[X] (RatFunc k) c ▸ hF0 _
  have h_weight_bounded_2 (a) : valuation_weight_filtration.coeff_in_filter_scaled Φ 0 m (W a) := fun j _ => by rw [zero_mul]; exact hF0 (a.coeff j)
  have coeff_in_filter (i j) : (W (ε i)).coeff j ∈ Φ.F (-((e + m + 1 : ℕ) : ℤ) * (p : ℤ) ^ j) := by
    obtain ⟨c, hc⟩ := hε i j
    have h := Φ.mul (Φ.pow hΦ.mem ((e + m + 1) * p ^ j)) (hF0 c)
    rw [← map_pow (algebraMap k[X] (RatFunc k)), ← map_mul, ← hc] at h
    rw [show -((e + m + 1 : ℕ) : ℤ) * (p : ℤ) ^ j = ((e + m + 1) * p ^ j : ℕ) * -1 + 0 by
      push_cast; ring]
    exact h
  have existence_special_eigenvector : (fun i => W ((valuation_weight_filtration.multiplicative_action_instance (B' b) ![u ^ e * u', l] + ε) i)) = valuation_weight_filtration.multiplicative_action_instance (B' b)
      (fun i => W u ^ ![e, 0] i * ![W u', W l] i + valuation_weight_filtration.multiplicative_action_instance B (fun i => W (ε i)) i) := by
    rw [valuation_weight_filtration.matrix_vec_mul_add, valuation_weight_filtration.witt_matrix_action_mul, hB, valuation_weight_filtration.gl_rep_one]
    funext i
    rw [Pi.add_apply, map_add, hW, valuation_weight_filtration.witt_matrix_action_commutes_with_map]
    congr 2
    funext i
    fin_cases i <;> simp
  have hsum : ∑ i, ![e, 0] i = e := by simp [Fin.sum_univ_two]
  have key := valuation_weight_filtration.adjusted_weight_evaluation.mem_open_map_mul (Z := W u) (S := ![W u', W l]) (η := valuation_weight_filtration.multiplicative_action_instance B fun i => W (ε i))
    (e := ![e, 0]) (i0 := 0) (E := e + m + 1) hΦ hk hP b he (fun i => by fin_cases i <;> simp)
    (h_weight_bounded_2 u) (show algebraMap k[X] (RatFunc k) (u.coeff 0) = _ by rw [hu])
    (fun i => by fin_cases i <;> exact h_weight_bounded_2 _) (fun i => by fin_cases i; exacts [hU _ hu', hU _ hl])
    (fun i => valuation_weight_filtration.coeff_in_filter_scaled.multiplicative_action_instance hk B (fun i j _ => coeff_in_filter i j) i) (by rwa [hsum])
  rw [hsum, ← existence_special_eigenvector] at key
  exact key

def wt (p : ℕ) {ι : Type} {dep : ι → ℕ} (I : spanning_communicator_condition dep) : ℕ :=
  Finsupp.weight (fun v : tree_node_tree_pullback_submodule dep => p ^ v.1.2) I

theorem divisibility_of_D_eval [Infinite k] {Q : main_hypotheses_bundle_automorphic_transfer_framework_2 K (fun _ : Fin 2 => m + 1)}
    (hP : valuation_weight_filtration.bounded_pole_structure B' m μ₁ μ₂ T (rename (fun v : tree_node_tree_pullback_submodule (fun _ : Fin 2 => m + 1) => v.1) Q)) (b : β)
    {B : Matrix (Fin 2) (Fin 2) (WittVector p K)} (hB : B' b * B = 1) {e : ℕ} (he : ¬ p ∣ e)
    {u u' l : WittVector p k[X]} (hu : u.coeff 0 = Polynomial.X) (hu' : (u'.coeff 0).eval 0 ≠ 0)
    (hl : (l.coeff 0).eval 0 ≠ 0) (I : spanning_communicator_condition (fun _ : Fin 2 => m + 1)) :
    Polynomial.X ^ (μ₁ * e - (μ₂ + 2 * T * e) - (e + m + 1) * wt p I) ∣
      ev K _ (valuation_weight_filtration.multiplicative_action_instance (B' b) ![u ^ e * u', l]) (D p K I Q) := by
  let w : tree_node_tree_pullback_submodule (fun _ : Fin 2 => m + 1) → ℕ := fun v => (e + m + 1) * p ^ v.1.2
  have hwt : Finsupp.weight w I = (e + m + 1) * wt p I := by
    simp only [w, wt, Finsupp.weight_apply, Finsupp.mul_sum, smul_eq_mul]
    exact Finsupp.sum_congr fun v _ => by ring
  have hG : ev K _ (valuation_weight_filtration.multiplicative_action_instance (B' b) ![u ^ e * u', l]) (D p K I Q) = (MvPolynomial.map
      (ev K _ (valuation_weight_filtration.multiplicative_action_instance (B' b) ![u ^ e * u', l])).toRingHom (distance_bound_for_approximants_probabilistic_independence_bounds p _ K Q)).coeff I := by
    rw [coeff_map, d_eq_coeff_of]
    rfl
  rw [← hwt, hG]
  refine valuation_weight_filtration.polynomial_coeff_divisibility_bound w Polynomial.X_ne_zero _ _ (fun ξ => ?_) I
  set ε : triplet_structure p (Fin 2) k[X] := fun i => WittVector.mk p fun j => if h : j < m + 1 then
    Polynomial.X ^ ((e + m + 1) * p ^ j) * Polynomial.C (ξ ⟨(i, j), h⟩) else 0 with hε
  have h_coeff_zero_8 (i j) : Polynomial.X ^ ((e + m + 1) * p ^ j) ∣ (ε i).coeff j := by
    rw [hε, WittVector.coeff_mk]
    split_ifs <;> simp
  have log_height_bound_2 (J : spanning_communicator_condition (fun _ : Fin 2 => m + 1)) : ev K _ ε (monomial J 1) =
      ∏ v ∈ J.support, (Polynomial.X ^ w v * Polynomial.C (ξ v)) ^ J v := by
    rw [ev, aeval_monomial, map_one, one_mul, Finsupp.prod]
    refine Finset.prod_congr rfl fun v _ => ?_
    rw [hε, WittVector.coeff_mk, dif_pos v.2]
    all_goals rfl
  have hdvd := divisibility_of_eval_under_conditions hP b hB he hu hu' hl h_coeff_zero_8
  rw [ev_rename_eq_ev, ev_add_eq_sum_D _ ε Q (subset_refl _)] at hdvd
  rw [eval_map, eval₂_eq]
  convert hdvd using 2 with J _
  rw [log_height_bound_2]
  all_goals rfl

end entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions.matrix_witt_frobenius_action
