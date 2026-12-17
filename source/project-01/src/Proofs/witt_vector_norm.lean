import Proofs.witt_vector_filtration_6
import Proofs.witt_vector_predicate_closure
import Proofs.unit_inversion_degree
import Proofs.witt_valuation_filtration
import Proofs.witt_vector_ghost_component

noncomputable section
namespace bounded_height_framework_2.witt_vector_valuation_filtration
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial bounded_height_framework_2.V bounded_height_framework_2.height_bound_implications.ratio_in_submodule
open bounded_height_framework_2.V.number_field_p_adic_transfer (specialize cone_lift_structure independent_pair_structure coordinate_dependence)
open bounded_height_framework_2.V.primcodable_structure (bounded_height_number_field_conditions)
open entropy_decomposition_determinant.probabilistic_independence_bounds (alg_closure)
open Fintype (card)
open bounded_height_framework_2.algebraic_number_theory_minkowski

namespace witt_vector_norm_bounds

section Laws
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {n : ℕ} {η S : Type} [CommRing S]
  [Algebra K S] {x : η → WittVector p S}

theorem predicate_monotone_real_bound (hL : abelian_variety_data.witt_filtration_axioms_witt_vector_valuation_filtration_2) {c c' : ℝ} {a : WittVector p S} (h : abelian_variety_data.derivation_in_unit_ball p K n x c a)
    (hc : c ≤ c') : abelian_variety_data.derivation_in_unit_ball p K n x c' a := fun j hj => by
  have hle : c * (p : ℝ) ^ (j + 1) / (p : ℝ) ^ n ≤ c' * (p : ℝ) ^ (j + 1) / (p : ℝ) ^ n := by gcongr
  exact (hL p K n η S x).1 hle (h j hj)

theorem predicate_monotone_nat_bound (hL : abelian_variety_data.witt_filtration_axioms_witt_vector_valuation_filtration_2) {c c' : ℕ} {a : WittVector p S} (h : abelian_variety_data.derivation_in_unit_ball p K n x c a)
    (hc : c ≤ c') : abelian_variety_data.derivation_in_unit_ball p K n x c' a :=
  predicate_monotone_real_bound hL h (Nat.cast_le.2 hc)

omit [CharP K p] in
theorem predicate_holds_at_zero_witt_vector_predicate_closure (c : ℝ) : abelian_variety_data.derivation_in_unit_ball p K n x c 0 := fun j _ => by
  rw [WittVector.zero_coeff]; exact Submodule.zero_mem _

omit [CharP K p] in
theorem norm_map_le_x (w : WittVector p K) (c : ℕ) :
    abelian_variety_data.derivation_in_unit_ball p K n x c (WittVector.map (algebraMap K S) w) := fun j _ => by
  rw [WittVector.map_coeff]
  refine abelian_variety_data.set_monotone_in_radius_gauss_norm_submodule p K n x ?_ (abelian_variety_data.algebraMap_in_valuation_zero p K n x _)
  positivity

theorem teichmuller_coeff_bound_base (hL : abelian_variety_data.witt_filtration_axioms_witt_vector_valuation_filtration_2) (l : η) : abelian_variety_data.derivation_in_unit_ball p K n x ((1 : ℕ) : ℝ) (x l) := by
  rw [Nat.cast_one]; exact (hL p K n η S x).2.2.2.1 l

theorem predicate_holds_integer_coe (hL : abelian_variety_data.witt_filtration_axioms_witt_vector_valuation_filtration_2) (c : ℕ) (m : ℤ) : abelian_variety_data.derivation_in_unit_ball p K n x c (m : WittVector p S) :=
  predicate_monotone_real_bound hL ((hL p K n η S x).2.2.2.2.1 m) (Nat.cast_nonneg c)

theorem predicate_closed_under_addition_witt_vector_predicate_closure (hL : abelian_variety_data.witt_filtration_axioms_witt_vector_valuation_filtration_2) {c : ℕ} {a b : WittVector p S} (ha : abelian_variety_data.derivation_in_unit_ball p K n x c a)
    (hb : abelian_variety_data.derivation_in_unit_ball p K n x c b) : abelian_variety_data.derivation_in_unit_ball p K n x c (a + b) :=
  ((hL p K n η S x).2.2.2.2.2.1 c a b ha hb).1

theorem predicate_multiplicative_bound (hL : abelian_variety_data.witt_filtration_axioms_witt_vector_valuation_filtration_2) {c c' : ℕ} {a b : WittVector p S} (ha : abelian_variety_data.derivation_in_unit_ball p K n x c a)
    (hb : abelian_variety_data.derivation_in_unit_ball p K n x c' b) : abelian_variety_data.derivation_in_unit_ball p K n x ((c + c' : ℕ) : ℝ) (a * b) :=
  (hL p K n η S x).2.2.2.2.2.2.1 c c' a b ha hb

theorem predicate_power_bound (hL : abelian_variety_data.witt_filtration_axioms_witt_vector_valuation_filtration_2) {c : ℕ} {a : WittVector p S} (ha : abelian_variety_data.derivation_in_unit_ball p K n x c a) (m : ℕ) :
    abelian_variety_data.derivation_in_unit_ball p K n x ((m * c : ℕ) : ℝ) (a ^ m) := by
  induction m with
  | zero => simpa using predicate_holds_integer_coe hL (x := x) 0 1
  | succ m ih => rw [pow_succ, Nat.succ_mul]; exact predicate_multiplicative_bound hL ih ha

theorem predicate_closed_under_finset_sum (hL : abelian_variety_data.witt_filtration_axioms_witt_vector_valuation_filtration_2) {c : ℕ} {α : Type} (s : Finset α) (f : α → WittVector p S)
    (h : ∀ i ∈ s, abelian_variety_data.derivation_in_unit_ball p K n x c (f i)) : abelian_variety_data.derivation_in_unit_ball p K n x c (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using predicate_holds_at_zero_witt_vector_predicate_closure (x := x) (K := K) (n := n) (c : ℝ)
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact predicate_closed_under_addition_witt_vector_predicate_closure hL (h i (Finset.mem_insert_self _ _)) (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem witt_vector_level_prod (hL : abelian_variety_data.witt_filtration_axioms_witt_vector_valuation_filtration_2) {c : ℕ} {α : Type} (s : Finset α) (f : α → WittVector p S)
    (h : ∀ i ∈ s, abelian_variety_data.derivation_in_unit_ball p K n x c (f i)) : abelian_variety_data.derivation_in_unit_ball p K n x ((s.card * c : ℕ) : ℝ) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using predicate_holds_integer_coe hL (x := x) 0 1
  | insert i s hi ih =>
    rw [Finset.prod_insert hi]
    refine predicate_monotone_nat_bound hL (predicate_multiplicative_bound hL (h i (Finset.mem_insert_self _ _))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))) (le_of_eq ?_)
    rw [Finset.card_insert_of_notMem hi]
    ring

theorem norm_eval2hom_le (hL : abelian_variety_data.witt_filtration_axioms_witt_vector_valuation_filtration_2) {α : Type} (v : α → WittVector p S) {T g : ℕ}
    (ratio_le_sum_cross : ∀ i, abelian_variety_data.derivation_in_unit_ball p K n x T (v i)) (f : MvPolynomial α ℤ) (hf : f.totalDegree ≤ g) :
    abelian_variety_data.derivation_in_unit_ball p K n x ((g * T : ℕ) : ℝ) (eval₂Hom (Int.castRingHom (WittVector p S)) v f) := by
  classical
  rw [coe_eval₂Hom, eval₂_eq]
  refine predicate_closed_under_finset_sum hL _ _ fun d hd => ?_
  have H_product_rule : ∀ s : Finset α,
      abelian_variety_data.derivation_in_unit_ball p K n x (((∑ i ∈ s, d i) * T : ℕ) : ℝ) (∏ i ∈ s, v i ^ d i) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using predicate_holds_integer_coe hL (x := x) 0 1
    | insert i s hi ih =>
      rw [Finset.prod_insert hi, Finset.sum_insert hi]
      exact predicate_monotone_nat_bound hL (predicate_multiplicative_bound hL (predicate_power_bound hL (ratio_le_sum_cross i) (d i)) ih) (le_of_eq (by ring))
  have total_coeff_degree : (∑ i ∈ d.support, d i) ≤ g := (le_totalDegree hd).trans hf
  refine predicate_monotone_nat_bound hL (predicate_multiplicative_bound hL (predicate_holds_integer_coe hL 0 (f.coeff d)) (H_product_rule d.support)) ?_
  rw [zero_add]
  exact Nat.mul_le_mul_right T total_coeff_degree

theorem norm_split_eval_le (hL : abelian_variety_data.witt_filtration_axioms_witt_vector_valuation_filtration_2) {α β : Type} (c : α → WittVector p S) (z : β → WittVector p S) {T g : ℕ}
    (hc : ∀ i, abelian_variety_data.derivation_in_unit_ball p K n x T (c i)) (hz : ∀ i, abelian_variety_data.derivation_in_unit_ball p K n x T (z i))
    (f : MvPolynomial (α ⊕ β) ℤ) (hf : f.totalDegree ≤ g) : abelian_variety_data.derivation_in_unit_ball p K n x ((g * T : ℕ) : ℝ) (ring_hom_from_pq c z f) :=
  norm_eval2hom_le hL (Sum.elim c z) (fun i => by cases i with | inl i => exact hc i | inr i => exact hz i) f hf

omit [Fact p.Prime] [CharP K p] in
theorem coeff_zero_bound (hn : 0 < n) {c : ℕ} {a : WittVector p S} (h : abelian_variety_data.derivation_in_unit_ball p K n x c a) :
    a.coeff 0 ∈ abelian_variety_data.witt_filter_submodule p K n x ((c : ℝ) * ((p : ℝ) / (p : ℝ) ^ n)) := by
  have h0 := h 0 hn
  rwa [zero_add, pow_one, mul_div_assoc] at h0

omit [CharP K p] in
theorem aeval_in_over_ring {σ : Type} (f : σ → S) {q : ℝ} (hq : 0 ≤ q) (hf : ∀ v, f v ∈ abelian_variety_data.witt_filter_submodule p K n x q)
    (P : MvPolynomial σ K) {D : ℕ} (hP : P.totalDegree ≤ D) : aeval f P ∈ abelian_variety_data.witt_filter_submodule p K n x (D * q) := by
  refine abelian_variety_data.aeval_valuation_bound_witt_vector_valuation_filtration_2 p K n x f (fun _ => q) hf P fun d hd => ?_
  have h1 : ((d.sum fun _ e => e : ℕ) : ℝ) ≤ D := by exact_mod_cast (le_totalDegree hd).trans hP
  rw [Finsupp.weight_apply]
  calc (d.sum fun _ e => e • q) = ((d.sum fun _ e => e : ℕ) : ℝ) * q := by
        simp [Finsupp.sum, nsmul_eq_mul, Finset.sum_mul]
    _ ≤ D * q := by gcongr

end Laws

theorem witt_vector_zero_coeff_eval {p : ℕ} [Fact p.Prime] {α β R : Type} [CommRing R] (c : α → WittVector p R)
    (z : β → WittVector p R) (f : MvPolynomial (α ⊕ β) ℤ) :
    (ring_hom_from_pq c z f).coeff 0 = ring_hom_from_pq (fun i => (c i).coeff 0) (fun i => (z i).coeff 0) f := by
  have h : (WittVector.constantCoeff (p := p) (R := R)).comp (ring_hom_from_pq c z) =
      ring_hom_from_pq (fun i => (c i).coeff 0) (fun i => (z i).coeff 0) :=
    ringHom_ext (fun r => by simp [ring_hom_from_pq]) fun i => by cases i <;> simp [ring_hom_from_pq]
  exact DFunLike.congr_fun h f

theorem tower_growth_bounds_height_specialization_bounds {g n : ℕ} (hn : n ≤ g) :
    1 + n * (1 + (g + (1 + g * g))) ≤ (g + 2) ^ 8 ∧ g * (1 + n * (1 + (g + (1 + g * g)))) ≤ (g + 2) ^ 8 ∧
      n * (g * (1 + n * (1 + (g + (1 + g * g)))) + (g + 2) ^ 3 * (1 + (1 + g * g))) ≤ (g + 2) ^ 8 ∧
      (g + 2) ^ 3 * (1 + (1 + g * g)) ≤ (g + 2) ^ 8 := by
  set M := g + 2 with hM
  have hM2 : 2 ≤ M := by omega
  have hT : 1 + n * (1 + (g + (1 + g * g))) ≤ M ^ 3 := by
    have h1 : n * (1 + (g + (1 + g * g))) ≤ g * (1 + (g + (1 + g * g))) := Nat.mul_le_mul_right _ hn
    have h2 : M ^ 3 = g * (1 + (g + (1 + g * g))) + 1 + (5 * g * g + 10 * g + 7) := by rw [hM]; ring
    omega
  have hB : 1 + (1 + g * g) ≤ M ^ 2 := by
    have h2 : M ^ 2 = 1 + (1 + g * g) + (4 * g + 2) := by rw [hM]; ring
    omega
  have h_cutoff_estimate : g * (1 + n * (1 + (g + (1 + g * g)))) ≤ M ^ 4 := by
    calc _ ≤ M * M ^ 3 := Nat.mul_le_mul (by omega) hT
      _ = M ^ 4 := by ring
  have hmono : ∀ a b, a ≤ b → M ^ a ≤ M ^ b := fun a b h => Nat.pow_le_pow_right (by omega) h
  have h5 : M ^ 3 * (1 + (1 + g * g)) ≤ M ^ 5 := by
    calc _ ≤ M ^ 3 * M ^ 2 := Nat.mul_le_mul_left _ hB
      _ = M ^ 5 := by ring
  refine ⟨hT.trans (hmono 3 8 (by norm_num)), h_cutoff_estimate.trans (hmono 4 8 (by norm_num)), ?_,
    h5.trans (hmono 5 8 (by norm_num))⟩
  calc _ ≤ M * (M ^ 5 + M ^ 5) := Nat.mul_le_mul (by omega) (Nat.add_le_add (h_cutoff_estimate.trans (hmono 4 5 (by norm_num))) h5)
    _ ≤ M * (M * M ^ 5) := Nat.mul_le_mul_left _ (by rw [← two_mul]; exact Nat.mul_le_mul_right _ hM2)
    _ ≤ M ^ 8 := by rw [← mul_assoc, ← pow_two, ← pow_add]; exact hmono _ _ (by norm_num)

end witt_vector_norm_bounds

variable {γ ι ζ φ μ κ : Type} [Fintype ι] [Fintype ζ] [Fintype φ] [Fintype μ] [DecidableEq μ] [Nonempty μ]

open witt_vector_norm_bounds in
theorem witt_vector_specialization_congruence (hL : abelian_variety_data.witt_filtration_axioms_witt_vector_valuation_filtration_2) (𝒜 : multivariate_polynomial_data_witt_vector_valuation_filtration_3 γ ι ζ φ μ κ) (n k g : ℕ) (den cof : μ → _)
    (num : μ → _) (hn : 0 < n) (hP : ∀ j, cone_lift_structure (𝒜.exp_linear_map j) (n * k) 0 (den j) (cof j) (num j))
    (hg : n + k + card φ + card μ ≤ g) (hsize : 𝒜.size_bound_class g)
    (hb : ∀ j, bounded_height_number_field_conditions g (den j) ∧ bounded_height_number_field_conditions g (cof j) ∧ ∀ l, bounded_height_number_field_conditions g (num j l))
    (p : ℕ) [Fact p.Prime] (c' : Option γ → witt_vector_over_Zp p) (c : γ → witt_vector_over_Zp p) (hc : ∀ a, c' (some a) = c' none * c a)
    (S : Type) [Field S] [Algebra (alg_closure p) S] [CharP S p] (X : Option ι ⊕ μ × (φ × Fin 4 ⊕ Fin 2) → WittVector p S)
    (E : WittVector p S) (hE : witt_eval_hom_witt_vector_polynomial_idioms p (alg_closure p) X (specialize c' (∏ j, rename (sum_map_id_inl j) (den j))) * E = 1) :
    let cS : γ → WittVector p S := fun a => WittVector.map (algebraMap (alg_closure p) S) (c a)
    let y : Option (Option ι ⊕ μ × (φ × Fin 4 ⊕ Fin 2)) → WittVector p S := fun o => o.elim E X
    ∃ (t : ι → WittVector p S) (analytic_functions_and_graded_rings u : WittVector p S),
      (∀ l, X (.inl (some l)) = X (.inl none) * t l) ∧ ring_hom_from_pq cS t 𝒜.D * analytic_functions_and_graded_rings = 1 ∧
      u * (WittVector.map (algebraMap (alg_closure p) S) (c' none) * X (.inl none)) ^ g = 1 ∧
      (∀ l, abelian_variety_data.derivation_in_unit_ball p (alg_closure p) n y (((g + 2) ^ 8 : ℕ) : ℝ) (t l)) ∧
      abelian_variety_data.derivation_in_unit_ball p (alg_closure p) n y (((g + 2) ^ 8 : ℕ) : ℝ) analytic_functions_and_graded_rings ∧ abelian_variety_data.derivation_in_unit_ball p (alg_closure p) n y (((g + 2) ^ 8 : ℕ) : ℝ) u ∧
      abelian_variety_data.derivation_in_unit_ball p (alg_closure p) n y (((g + 2) ^ 8 : ℕ) : ℝ) (ring_hom_from_pq cS t 𝒜.D) ∧
      (∀ j f, abelian_variety_data.derivation_in_unit_ball p (alg_closure p) n y (((g + 2) ^ 8 : ℕ) : ℝ) (ring_hom_from_pq cS t (𝒜.β j f))) ∧
      (∀ j f i, abelian_variety_data.derivation_in_unit_ball p (alg_closure p) n y (((g + 2) ^ 8 : ℕ) : ℝ) (ring_hom_from_pq cS t (𝒜.z j f i))) ∧
      ∀ j f, ∃ v ∈ abelian_variety_data.witt_filter_submodule p (alg_closure p) n y (((g + 2) ^ 8 : ℕ) : ℝ),
        v * (ring_hom_from_pq cS t (𝒜.β j f)).coeff 0 ^ p ^ (n - 1) = 1 := by
  intro cS y
  classical
  have hnle : n ≤ g := by omega
  have hμ : card μ ≤ g := by omega
  set q : ℝ := (p : ℝ) / (p : ℝ) ^ n with h_def_q
  have hq : 0 ≤ q := by positivity
  set B : ℕ := 1 + g * g with filter_set
  obtain ⟨lifted_map_fn, h_c_prime_in_sphere⟩ : ∃ f : Option γ → WittVector p S, ∀ o, f o = WittVector.map (algebraMap (alg_closure p) S) (c' o) :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨witt_vec_fn, witt_vector_exists_2⟩ : ∃ f : μ → independent_pair_structure ι φ → WittVector p S, ∀ j w, f j w = X (Sum.map id (fun w => (j, w)) w) :=
    ⟨_, fun _ _ => rfl⟩
  have hx0 : ∀ j, witt_vec_fn j (.inl none) = X (.inl none) := fun j => by rw [witt_vector_exists_2]; rfl
  have hxs : ∀ j l, witt_vec_fn j (.inl (some l)) = X (.inl (some l)) := fun j l => by rw [witt_vector_exists_2]; rfl
  have imag_lower_bound : ∀ a, lifted_map_fn (some a) = lifted_map_fn none * cS a := fun a => by rw [h_c_prime_in_sphere, h_c_prime_in_sphere, hc a, map_mul]
  have H_product_rule : (∏ j, ring_hom_from_pq lifted_map_fn (witt_vec_fn j) (den j)) * E = 1 := by
    refine Eq.trans ?_ hE
    rw [bounded_height_framework_2.V.number_field_p_adic_transfer.reduction_step_mod_p.specialize_commutes_with_map_witt_vector_ghost_component_ball_bounds, map_prod]
    congr 1
    refine Finset.prod_congr rfl fun j _ => ?_
    simp only [ring_hom_from_pq, coe_eval₂Hom, eval₂_rename]
    congr 1
    funext a
    rcases a with a | a | a <;> simp [h_c_prime_in_sphere, witt_vector_exists_2, sum_map_id_inl]
  obtain ⟨eta_to_nat, h_split_vars_def⟩ : ∃ f : μ → WittVector p S,
      ∀ j, f j = E * ∏ j' ∈ Finset.univ.erase j, ring_hom_from_pq lifted_map_fn (witt_vec_fn j') (den j') := ⟨_, fun _ => rfl⟩
  have den_inverse : ∀ j, ring_hom_from_pq lifted_map_fn (witt_vec_fn j) (den j) * eta_to_nat j = 1 := fun j => by
    rw [h_split_vars_def]
    refine Eq.trans ?_ H_product_rule
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
    ring
  have hdu : ∀ j, IsUnit (ring_hom_from_pq lifted_map_fn (witt_vec_fn j) (den j)) := fun j => isUnit_of_dvd_one ⟨_, (den_inverse j).symm⟩
  obtain ⟨ring_int_embedding⟩ := ‹Nonempty μ›
  obtain ⟨hcu, hxu⟩ := ((hP ring_int_embedding) (WittVector p S) lifted_map_fn (witt_vec_fn ring_int_embedding)).1 (hdu ring_int_embedding)
  rw [hx0] at hxu
  obtain ⟨index_reindexing_map, hix⟩ := hxu.exists_right_inv
  obtain ⟨t, h_t_def_2⟩ : ∃ f : ι → WittVector p S, ∀ l, f l = X (.inl (some l)) * index_reindexing_map := ⟨_, fun _ => rfl⟩
  have ht : ∀ l, X (.inl (some l)) = X (.inl none) * t l := fun l => by rw [h_t_def_2, mul_left_comm, hix, mul_one]
  have bounded_integral_power_and_root : ∀ (R : Type) [CommRing R] (c : γ → R) (t : ι → R) j, poly_eval_via_split_hom c t 0 (𝒜.exp_linear_map j).W = 0 := by
    intros; simp [multivariate_polynomial_data_witt_vector_valuation_filtration_3.exp_linear_map, poly_eval_via_split_hom]
  have h_remainder_31 : ∀ j (R : Type) [CommRing R] (c' : Option γ → R) (c : γ → R) (x : independent_pair_structure ι φ → R) (t : ι → R),
      (∀ a, c' (some a) = c' none * c a) → (∀ l, x (.inl (some l)) = x (.inl none) * t l) →
      IsUnit (ring_hom_from_pq c' x (den j)) → IsUnit (ring_hom_from_pq c t 𝒜.D) ∧ ∀ f, IsUnit (ring_hom_from_pq c t (𝒜.β j f)) := by
    intro j R _ c' c x t hc hx h
    have h1 := (((hP j) R c' x).2 c t 0 hc hx (bounded_integral_power_and_root R c t j)).1.1 h
    refine ⟨h1.2.2.1, fun f => ?_⟩
    simpa [multivariate_polynomial_data_witt_vector_valuation_filtration_3.exp_linear_map, poly_eval_via_split_hom] using h1.2.2.2.1 f
  have hxj : ∀ j l, witt_vec_fn j (.inl (some l)) = witt_vec_fn j (.inl none) * t l := fun j l => by rw [hxs, hx0]; exact ht l
  have h_dual_deriv_2 : IsUnit (ring_hom_from_pq cS t 𝒜.D) := (h_remainder_31 ring_int_embedding _ lifted_map_fn cS (witt_vec_fn ring_int_embedding) t imag_lower_bound (hxj ring_int_embedding) (hdu ring_int_embedding)).1
  obtain ⟨analytic_functions_and_graded_rings, h_one_le_pow_6⟩ := h_dual_deriv_2.exists_right_inv
  have hc0 : (c' none).coeff 0 ≠ 0 := by
    intro h0
    apply (hcu.map (WittVector.constantCoeff (p := p) (R := S))).ne_zero
    change (lifted_map_fn none).coeff 0 = 0
    rw [h_c_prime_in_sphere, WittVector.map_coeff, h0, map_zero]
  obtain ⟨bounded_integrality_implies_subring, hic⟩ := (WittVector.isUnit_of_coeff_zero_ne_zero _ hc0).exists_right_inv
  have h_witt_map_eq_one : lifted_map_fn none * WittVector.map (algebraMap (alg_closure p) S) bounded_integrality_implies_subring = 1 := by rw [h_c_prime_in_sphere, ← map_mul, hic, map_one]
  have h_step_cond : ∀ v, abelian_variety_data.derivation_in_unit_ball p (alg_closure p) n y ((1 : ℕ) : ℝ) (X v) := fun v => teichmuller_coeff_bound_base hL (some v)
  have h_intro_110 : abelian_variety_data.derivation_in_unit_ball p (alg_closure p) n y ((1 : ℕ) : ℝ) E := teichmuller_coeff_bound_base hL none
  have h_poly_comb : ∀ j, abelian_variety_data.derivation_in_unit_ball p (alg_closure p) n y (B : ℝ) (eta_to_nat j) := fun j => by
    rw [h_split_vars_def]
    have hf : ∀ j' ∈ Finset.univ.erase j, abelian_variety_data.derivation_in_unit_ball p (alg_closure p) n y ((g * 1 : ℕ) : ℝ) (ring_hom_from_pq lifted_map_fn (witt_vec_fn j') (den j')) :=
      fun j' _ => norm_split_eval_le hL lifted_map_fn (witt_vec_fn j') (fun o => by rw [h_c_prime_in_sphere]; exact norm_map_le_x _ 1)
        (fun w => by rw [witt_vector_exists_2]; exact h_step_cond _) (den j') (hb j').1.1
    refine predicate_monotone_nat_bound hL (predicate_multiplicative_bound hL h_intro_110 (witt_vector_level_prod hL _ _ hf)) ?_
    have hcard : (Finset.univ.erase j).card ≤ g :=
      Finset.card_erase_le.trans (by rw [Finset.card_univ]; exact hμ)
    rw [mul_one]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right g hcard) 1
  have key : ∀ j (P : MvPolynomial (γ ⊕ ι) ℤ), bounded_height_number_field_conditions g P →
      (∀ (R : Type) [CommRing R] (c' : Option γ → R) (c : γ → R) (x : independent_pair_structure ι φ → R) (t : ι → R),
        (∀ a, c' (some a) = c' none * c a) → (∀ l, x (.inl (some l)) = x (.inl none) * t l) →
        IsUnit (ring_hom_from_pq c' x (den j)) → IsUnit (ring_hom_from_pq c t P)) →
      index_reindexing_map.coeff 0 ∈ abelian_variety_data.witt_filter_submodule p (alg_closure p) n y (((g + B : ℕ) : ℝ) * q) ∧
      ∃ b ∈ abelian_variety_data.witt_filter_submodule p (alg_closure p) n y ((((g + 2) ^ 3 * (1 + B) : ℕ) : ℝ) * q),
        (ring_hom_from_pq cS t P).coeff 0 * b = 1 := by
    intro j P hPb surj_witness
    obtain ⟨v, w, m, ratio_le_sum_cross, hw, hm, hS⟩ := unit_inversion_with_degree_bounds (den j) P (hb j).1 hPb
      (fun R _ c' x h => (((hP j) R c' x).1 h).2) surj_witness (fun o => (c' o).coeff 0) (fun a => (c a).coeff 0)
      (fun a => by rw [hc a]; exact WittVector.mul_coeff_zero _ _)
    obtain ⟨weighted_assignment_eval, hxb⟩ : ∃ f : independent_pair_structure ι φ → S, ∀ w, f w = (witt_vec_fn j w).coeff 0 := ⟨_, fun _ => rfl⟩
    have hden : ring_hom_from_pq (fun o => algebraMap (alg_closure p) S ((c' o).coeff 0)) weighted_assignment_eval (den j) * (eta_to_nat j).coeff 0 = 1 := by
      have h1 := congrArg (fun a : WittVector p S => a.coeff 0) (den_inverse j)
      simp only [WittVector.mul_coeff_zero, WittVector.one_coeff_zero, witt_vector_zero_coeff_eval] at h1
      have h_c0_ne_zero : (fun i => (lifted_map_fn i).coeff 0) = fun o => algebraMap (alg_closure p) S ((c' o).coeff 0) :=
        funext fun o => by rw [h_c_prime_in_sphere, WittVector.map_coeff]
      have h_abv_pos : (fun i => (witt_vec_fn j i).coeff 0) = weighted_assignment_eval := funext fun w => (hxb w).symm
      rw [h_c0_ne_zero, h_abv_pos] at h1
      exact h1
    obtain ⟨h0, h1⟩ := hS S weighted_assignment_eval ((eta_to_nat j).coeff 0) hden
    have h_eval_zero_13 : weighted_assignment_eval (.inl none) * index_reindexing_map.coeff 0 = 1 := by
      have h2 := congrArg (fun a : WittVector p S => a.coeff 0) hix
      simp only [WittVector.mul_coeff_zero, WittVector.one_coeff_zero] at h2
      rw [hxb, hx0]
      exact h2
    have heq : index_reindexing_map.coeff 0 = aeval weighted_assignment_eval v * (eta_to_nat j).coeff 0 :=
      mul_left_cancel₀ (left_ne_zero_of_mul_eq_one h0) (h_eval_zero_13.trans h0.symm)
    have h_witt_filter_eval : ∀ w, weighted_assignment_eval w ∈ abelian_variety_data.witt_filter_submodule p (alg_closure p) n y (((1 : ℕ) : ℝ) * q) := fun w => by
      rw [hxb, witt_vector_exists_2]; exact coeff_zero_bound hn (h_step_cond _)
    have integral_valued_implies_bounded_denominator : 0 ≤ ((1 : ℕ) : ℝ) * q := mul_nonneg (Nat.cast_nonneg _) hq
    have bilinear_form_action_on_e_j : (eta_to_nat j).coeff 0 ∈ abelian_variety_data.witt_filter_submodule p (alg_closure p) n y ((B : ℝ) * q) := coeff_zero_bound hn (h_poly_comb j)
    have h_mem_set_4 := aeval_in_over_ring weighted_assignment_eval integral_valued_implies_bounded_denominator h_witt_filter_eval v ratio_le_sum_cross
    constructor
    · rw [heq]
      refine abelian_variety_data.set_monotone_in_radius_gauss_norm_submodule p (alg_closure p) n y (le_of_eq ?_) (abelian_variety_data.level_set_mul p (alg_closure p) n y h_mem_set_4 bilinear_form_action_on_e_j)
      push_cast; ring
    · refine ⟨aeval weighted_assignment_eval w * (eta_to_nat j).coeff 0 ^ m, ?_, ?_⟩
      · have w_in_s := aeval_in_over_ring weighted_assignment_eval integral_valued_implies_bounded_denominator h_witt_filter_eval w hw
        have hem := abelian_variety_data.level_set_pow p (alg_closure p) n y bilinear_form_action_on_e_j m
        refine abelian_variety_data.set_monotone_in_radius_gauss_norm_submodule p (alg_closure p) n y ?_ (abelian_variety_data.level_set_mul p (alg_closure p) n y w_in_s hem)
        have hm' : (m : ℝ) ≤ ((g + 2 : ℕ) : ℝ) ^ 3 := by exact_mod_cast hm
        have h_b_ne_zero : 0 ≤ (B : ℝ) * q := mul_nonneg (Nat.cast_nonneg _) hq
        have := mul_le_mul_of_nonneg_right hm' h_b_ne_zero
        push_cast at this ⊢
        nlinarith
      · have height_of_finite_family_nonneg : (fun l => (t l).coeff 0) = fun l => weighted_assignment_eval (.inl (some l)) * (aeval weighted_assignment_eval v * (eta_to_nat j).coeff 0) := by
          funext l
          rw [h_t_def_2, WittVector.mul_coeff_zero, heq, hxb, hxs]
        have aux_claim_2 : (fun i => (cS i).coeff 0) = fun a => algebraMap (alg_closure p) S ((c a).coeff 0) :=
          funext fun a => WittVector.map_coeff _ _ _
        rw [witt_vector_zero_coeff_eval, height_of_finite_family_nonneg, aux_claim_2]
        exact h1
  obtain ⟨key_result, -⟩ := key ring_int_embedding 𝒜.D hsize.1 fun R _ c' c x t hc hx h => (h_remainder_31 ring_int_embedding R c' c x t hc hx h).1
  have h_poly_comb_heights : abelian_variety_data.derivation_in_unit_ball p (alg_closure p) n y ((n * (1 + (g + B)) : ℕ) : ℝ) index_reindexing_map :=
    inverse_bound_scaling hL y (c := 1) (c₀ := g + B) (h_step_cond (.inl none)) (by rw [mul_div_assoc]; exact key_result) hix
  have htS : ∀ l, abelian_variety_data.derivation_in_unit_ball p (alg_closure p) n y ((1 + n * (1 + (g + B)) : ℕ) : ℝ) (t l) := fun l => by
    rw [h_t_def_2]; exact predicate_multiplicative_bound hL (h_step_cond _) h_poly_comb_heights
  have h_intro_var_37 : ∀ P : MvPolynomial (γ ⊕ ι) ℤ, P.totalDegree ≤ g →
      abelian_variety_data.derivation_in_unit_ball p (alg_closure p) n y ((g * (1 + n * (1 + (g + B))) : ℕ) : ℝ) (ring_hom_from_pq cS t P) := fun P hP =>
    norm_split_eval_le hL cS t (fun a => norm_map_le_x (c a) _) htS P hP
  obtain ⟨-, weighted_j_derivative, h_derivative_2, h_remaining_8⟩ := key ring_int_embedding 𝒜.D hsize.1 fun R _ c' c x t hc hx h => (h_remainder_31 ring_int_embedding R c' c x t hc hx h).1
  have coeff_zero_eq_derivative : analytic_functions_and_graded_rings.coeff 0 = weighted_j_derivative := by
    have h2 := congrArg (fun a : WittVector p S => a.coeff 0) h_one_le_pow_6
    simp only [WittVector.mul_coeff_zero, WittVector.one_coeff_zero] at h2
    exact mul_left_cancel₀ (left_ne_zero_of_mul_eq_one h_remaining_8) (h2.trans h_remaining_8.symm)
  have h_inverse_bound_2 := inverse_bound_scaling hL y (c := g * (1 + n * (1 + (g + B)))) (c₀ := (g + 2) ^ 3 * (1 + B))
    (h_intro_var_37 𝒜.D hsize.1.1) (by rw [mul_div_assoc, coeff_zero_eq_derivative]; exact h_derivative_2) h_one_le_pow_6
  have continuous_on_ball := tower_growth_bounds_height_specialization_bounds hnle
  have hpq : (p : ℝ) ^ (n - 1) * q = 1 := by
    rw [h_def_q, ← mul_div_assoc, ← pow_succ, Nat.sub_add_cancel hn,
      div_self (pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero))]
  refine ⟨t, analytic_functions_and_graded_rings, (WittVector.map (algebraMap (alg_closure p) S) bounded_integrality_implies_subring * index_reindexing_map) ^ g, ht, h_one_le_pow_6, ?_, fun l => ?_, ?_, ?_, ?_,
    fun j f => ?_, fun j f i => ?_, fun j f => ?_⟩
  · have h3 : WittVector.map (algebraMap (alg_closure p) S) bounded_integrality_implies_subring * index_reindexing_map * (lifted_map_fn none * X (.inl none)) = 1 := by
      rw [show WittVector.map (algebraMap (alg_closure p) S) bounded_integrality_implies_subring * index_reindexing_map * (lifted_map_fn none * X (.inl none)) =
        (lifted_map_fn none * WittVector.map (algebraMap (alg_closure p) S) bounded_integrality_implies_subring) * (X (.inl none) * index_reindexing_map) by ring, h_witt_map_eq_one, hix, one_mul]
    rw [← mul_pow, ← h_c_prime_in_sphere, h3, one_pow]
  · exact predicate_monotone_nat_bound hL (htS l) continuous_on_ball.1
  · exact predicate_monotone_nat_bound hL h_inverse_bound_2 continuous_on_ball.2.2.1
  · refine predicate_monotone_nat_bound hL (predicate_power_bound hL (predicate_multiplicative_bound hL (norm_map_le_x bounded_integrality_implies_subring 0) h_poly_comb_heights) g) ?_
    rw [zero_add]
    exact (Nat.mul_le_mul_left g (Nat.le_add_left _ 1)).trans continuous_on_ball.2.1
  · exact predicate_monotone_nat_bound hL (h_intro_var_37 𝒜.D hsize.1.1) continuous_on_ball.2.1
  · exact predicate_monotone_nat_bound hL (h_intro_var_37 _ (hsize.2.2.1 j f).1) continuous_on_ball.2.1
  · exact predicate_monotone_nat_bound hL (h_intro_var_37 _ (hsize.2.1 j f i).1) continuous_on_ball.2.1
  · obtain ⟨-, b, h_lin_indep_5, hb1⟩ := key j (𝒜.β j f) (hsize.2.2.1 j f)
      fun R _ c' c x t hc hx h => (h_remainder_31 j R c' c x t hc hx h).2 f
    refine ⟨b ^ p ^ (n - 1), ?_, by rw [← mul_pow, mul_comm, hb1, one_pow]⟩
    refine abelian_variety_data.set_monotone_in_radius_gauss_norm_submodule p (alg_closure p) n y ?_ (abelian_variety_data.level_set_pow p (alg_closure p) n y h_lin_indep_5 (p ^ (n - 1)))
    calc (((p ^ (n - 1) : ℕ) : ℝ) * ((((g + 2) ^ 3 * (1 + B) : ℕ) : ℝ) * q))
        = (((g + 2) ^ 3 * (1 + B) : ℕ) : ℝ) * ((p : ℝ) ^ (n - 1) * q) := by push_cast; ring
      _ = (((g + 2) ^ 3 * (1 + B) : ℕ) : ℝ) := by rw [hpq, mul_one]
      _ ≤ (((g + 2) ^ 8 : ℕ) : ℝ) := Nat.cast_le.2 continuous_on_ball.2.2.2

end bounded_height_framework_2.witt_vector_valuation_filtration
