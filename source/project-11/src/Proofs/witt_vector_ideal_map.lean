import Proofs.witt_vector_matrix_entry
import Proofs.witt_vector_valuation_rename
import Proofs.witt_vector_evaluation_3
import Proofs.witt_vector_variables
import Auxiliary.witt_teichmuller_twist
section

noncomputable section
namespace multivariate_polynomial_homogeneous.polynomial_system_degree_bounds
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial

section valuation_linear_combination_transcendence
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

theorem map_truncate_commute {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) {n : ℕ}
    {x y : WittVector p A} (h : WittVector.truncate n x = WittVector.truncate n y) :
    WittVector.truncate n (WittVector.map f x) = WittVector.truncate n (WittVector.map f y) := by
  rw [variable_filtration_witt_coefficient.witt_truncate_eq_iff] at h ⊢
  intro j hj
  rw [WittVector.map_coeff, WittVector.map_coeff, h j hj]

theorem truncate_map_evaluate {ι S : Type} [CommRing S] [Algebra K S] (n : ℕ) (z : witt_vector_family p ι
    S) (l : ι) :
    WittVector.truncate n (WittVector.map (ev K (fun _ : ι => n) z : computable_with_exp_bound K (fun _ : ι => n) →+* S)
      (teichm_ller_lift p (fun _ : ι => n) K l)) = WittVector.truncate n (z l) := by
  refine variable_filtration_witt_coefficient.witt_truncate_eq_iff.2 fun j hj => ?_
  rw [WittVector.map_coeff]
  show ev K (fun _ : ι => n) z ((teichm_ller_lift p (fun _ : ι => n) K l).coeff j) = _
  rw [show (teichm_ller_lift p (fun _ : ι => n) K l).coeff j = X (⟨(l, j), hj⟩ : tree_node_tree_pullback_submodule fun _ : ι => n) from
      dif_pos hj]
  exact ev_witt_X_is_coeff z _

theorem map_ev_commutes {ι S : Type} [CommRing S] [Algebra K S] (dep : ι → ℕ) (z : witt_vector_family p ι S)
    (c : WittVector p K) :
    WittVector.map (ev K dep z : computable_with_exp_bound K dep →+* S) (WittVector.map (C : K →+* computable_with_exp_bound K dep) c) =
      WittVector.map (algebraMap K S) c := by
  refine WittVector.ext fun j => ?_
  rw [WittVector.map_coeff, WittVector.map_coeff, WittVector.map_coeff]
  exact aeval_C _ _

theorem teichmuller_map_preserves_filtration_single {ι : Type} {dep : ι → ℕ} (Φ : valuation_weight_filtration.step_function_structure_entropy_decomposition_determinant (computable_with_exp_bound K dep)) (hΦ : ∀ c : K, C c ∈
    Φ.F 0) (m : ℕ)
    (c : WittVector p K) : valuation_weight_filtration.coeff_in_filter_scaled Φ 0 m (WittVector.map (C : K →+* computable_with_exp_bound K dep) c) := fun j _ => by
  rw [WittVector.map_coeff, zero_mul]
  exact hΦ _

theorem ideal_closed_under_sum_map {ι κ : Type} [Fintype κ] {dep : ι → ℕ} (Φ : valuation_weight_filtration.step_function_structure_entropy_decomposition_determinant (computable_with_exp_bound K dep))
    (hΦ : ∀ c : K, C c ∈ Φ.F 0) {γ : ℤ} {m : ℕ} (c : κ → WittVector p K) (w : κ → WittVector p (computable_with_exp_bound
        K dep))
    (hw : ∀ b, valuation_weight_filtration.coeff_in_filter_scaled Φ γ m (w b)) : valuation_weight_filtration.coeff_in_filter_scaled Φ γ m (∑ b, WittVector.map (C : K →+* computable_with_exp_bound K dep) (c b)
        * w b) :=
  valuation_weight_filtration.coeff_in_filter_scaled.finsum_x fun b _ => ((teichmuller_map_preserves_filtration_single Φ hΦ m (c b)).mul (hw b)).approx_eq_gamma (zero_add γ)

theorem ideal_preserved_under_map {ι ι' : Type} {h_dep : ι' → ℕ} (Φ : valuation_weight_filtration.step_function_structure_entropy_decomposition_determinant (computable_with_exp_bound K h_dep)) {γ : ℤ} {m :
    ℕ}
    (z : witt_vector_family p ι (computable_with_exp_bound K h_dep)) (l : ι) (h : valuation_weight_filtration.coeff_in_filter_scaled Φ γ m (z l)) :
    valuation_weight_filtration.coeff_in_filter_scaled Φ γ m (WittVector.map (ev K (fun _ : ι => m + 1) z : computable_with_exp_bound K (fun _ : ι => m + 1) →+* computable_with_exp_bound K
        h_dep)
      (teichm_ller_lift p (fun _ : ι => m + 1) K l)) := fun j hj => by
  rw [variable_filtration_witt_coefficient.witt_truncate_eq_iff.1 (truncate_map_evaluate (m + 1) z l) j (Nat.lt_succ_of_le hj)]
  exact h j hj

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem ghost_component_generator_in_filtration_one (m : ℕ) (l : ι) :
    valuation_weight_filtration.coeff_in_filter_scaled (graded_ideal_generator p (fun _ : ι => m + 1) K (m + 1) Finset.univ) 1 m (teichm_ller_lift p (fun _ : ι => m + 1)
        K l) :=
  (graded_ideal_coefficient_property (p := p) (dep := fun _ : ι => m + 1) (K := K) Finset.univ l m).approx_eq_gamma (by simp)

omit [Fact p.Prime] in
theorem negative_teck_in_ideal (m : ℕ) (l : ι) :
    valuation_weight_filtration.coeff_in_filter_scaled (valuation_weight_filtration.weight_filtration_valuation_weight_filtration K fun v : tree_node_tree_pullback_submodule (fun _ : ι => m + 1) => -(weight_exponent_function p (m + 1) Finset.univ v :
        ℤ)) (-1) m
      (teichm_ller_lift p (fun _ : ι => m + 1) K l) := by
  intro j hj
  have hj' : j < m + 1 := Nat.lt_succ_of_le hj
  rw [show (teichm_ller_lift p (fun _ : ι => m + 1) K l).coeff j = X (⟨(l, j), hj'⟩ : tree_node_tree_pullback_submodule fun _ : ι => m + 1)
      from dif_pos hj']
  have h := valuation_weight_filtration.variable_in_weight_filtration_valuation_weight_filtration (R := K) (fun v : tree_node_tree_pullback_submodule (fun _ : ι => m + 1) => -(weight_exponent_function p (m + 1)
      Finset.univ v : ℤ))
    ⟨(l, j), hj'⟩
  have hw : (-(weight_exponent_function (dep := fun _ : ι => m + 1) p (m + 1) Finset.univ ⟨(l, j), hj'⟩ : ℤ)) = -1 * (p
      : ℤ) ^ j := by
    simp [weight_exponent_function]
  rwa [hw] at h

theorem polynomial_filtration_bound {m : ℕ} {P : computable_with_exp_bound K fun _ : ι => m + 1} {x : ℤ} {γ : ℝ}
    (hP : P ∈ (graded_ideal_generator p (fun _ : ι => m + 1) K (m + 1) Finset.univ).F x) (hx : (x : ℝ) * p / (p :
        ℝ) ^ (m + 1) ≤ γ) :
    P ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => m + 1) K 1 γ := by
  have h := witt_filtration_valuation_bound.mem_weighted_set_from_filtration (p := p) (fun _ => le_rfl) hP
  simp only [witt_filtration_valuation_bound.weight_univ_eq_one] at h
  exact mem_closed_sublevel_iff.2 fun a ha => (mem_closed_sublevel_iff.1 h a ha).trans hx

theorem coeff_bound_from_filtration {m : ℕ} {z : WittVector p (computable_with_exp_bound K fun _ : ι => m + 1)} {c : ℕ}
    (hz : valuation_weight_filtration.coeff_in_filter_scaled (graded_ideal_generator p (fun _ : ι => m + 1) K (m + 1) Finset.univ) (c : ℤ) m z) {l : ℕ} (hl :
        l < m + 1) :
    z.coeff l ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => m + 1) K 1 (c * ((p : ℝ) ^ (l + 1) / (p : ℝ) ^ (m + 1))) :=
  polynomial_filtration_bound (hz l (Nat.le_of_lt_succ hl)) (le_of_eq (by push_cast; ring))

theorem witt_vector_coeff_p_adic_bound {m : ℕ} {z : WittVector p (computable_with_exp_bound K fun _ : ι => m + 1)}
    (hu : valuation_weight_filtration.coeff_in_filter_scaled (graded_ideal_generator p (fun _ : ι => m + 1) K (m + 1) Finset.univ) 1 m z)
    (hd : valuation_weight_filtration.coeff_in_filter_scaled (valuation_weight_filtration.weight_filtration_valuation_weight_filtration K fun v : tree_node_tree_pullback_submodule (fun _ : ι => m + 1) => -(weight_exponent_function p (m + 1) Finset.univ v :
        ℤ)) (-1) m z)
    {l : ℕ} (hl : l < m + 1) :
    z.coeff l ∈ weight_eq_submodule p (fun _ : ι => m + 1) K 1 ((p : ℝ) ^ (l + 1) / (p : ℝ) ^ (m + 1)) := by
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  have h1 := hu l (Nat.le_of_lt_succ hl)
  have h2 := hd l (Nat.le_of_lt_succ hl)
  rw [show (1 : ℤ) * (p : ℤ) ^ l = ((p ^ l : ℕ) : ℤ) by push_cast; ring] at h1
  rw [show (-1 : ℤ) * (p : ℤ) ^ l = -((p ^ l : ℕ) : ℤ) by push_cast; ring] at h2
  have h_coeff_eq_3 := valuation_weight_filtration.weight_filtration_nat_iff_le.1 h1
  have h2' := valuation_weight_filtration.weight_filtration_neg_iff.1 h2
  refine mem_valuation_set_iff_val_eq.2 fun a ha => ?_
  have hw : Finsupp.weight (weight_exponent_function p (m + 1) Finset.univ) a = p ^ l := le_antisymm (h_coeff_eq_3 a ha) (h2' a
      ha)
  have h3 := weight_finsupp_identity (p := p) (dep := fun _ : ι => m + 1) (n := m + 1) (fun _ =>
      le_rfl) Finset.univ a
  simp only [witt_filtration_valuation_bound.weight_univ_eq_one, hw] at h3
  push_cast at h3
  rw [eq_div_iff (by positivity), pow_succ]
  linear_combination (-1 : ℝ) * h3

end valuation_linear_combination_transcendence
end multivariate_polynomial_homogeneous.polynomial_system_degree_bounds
