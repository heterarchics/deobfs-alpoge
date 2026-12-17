import Proofs.witt_vector_filtration_13

noncomputable section
namespace bounded_height_framework_2.witt_vector_valuation_filtration
open MvPolynomial entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions bounded_height_framework_2.V bounded_height_framework_2.V.four_distinct_indices
open bounded_height_framework_2.height_bound_implications.ratio_in_submodule (local_chart_data_theta_series_lie_algebra)

namespace witt_truncation_weight

section section_name_19
variable {p : ℕ} [Fact p.Prime] {m : ℕ}

private def approx_agreement_structure {R : Type} [CommRing R] (m : ℕ) (x y : WittVector p R) : Prop :=
  WittVector.truncate (m + 1) x = WittVector.truncate (m + 1) y

private theorem renaming_ext_iff {R : Type} [CommRing R] {x y : WittVector p R} :
    approx_agreement_structure m x y ↔ ∀ j ≤ m, x.coeff j = y.coeff j := by
  constructor
  · intro h j hj
    have := congrArg (fun t => t.coeff (⟨j, by omega⟩ : Fin (m + 1))) h
    simpa [WittVector.coeff_truncate] using this
  · intro h
    exact TruncatedWittVector.ext fun i => by
      rw [WittVector.coeff_truncate, WittVector.coeff_truncate, h i (by omega)]

private theorem approx_agreement_structure.trans {R : Type} [CommRing R] {x y z : WittVector p R} (h : approx_agreement_structure m x y)
    (h' : approx_agreement_structure m y z) : approx_agreement_structure m x z := Eq.trans h h'

private theorem approx_agreement_structure.add {R : Type} [CommRing R] {x y x' y' : WittVector p R} (h : approx_agreement_structure m x x')
    (h' : approx_agreement_structure m y y') : approx_agreement_structure m (x + y) (x' + y') := by
  unfold approx_agreement_structure at *
  rw [map_add, map_add, h, h']

private theorem approx_agreement_structure.mul {R : Type} [CommRing R] {x y x' y' : WittVector p R} (h : approx_agreement_structure m x x')
    (h' : approx_agreement_structure m y y') : approx_agreement_structure m (x * y) (x' * y') := by
  unfold approx_agreement_structure at *
  rw [map_mul, map_mul, h, h']

private theorem approx_agreement_structure.G_sum {R α : Type} [CommRing R] (s : Finset α) {f g : α → WittVector p R}
    (h : ∀ a, approx_agreement_structure m (f a) (g a)) : approx_agreement_structure m (∑ a ∈ s, f a) (∑ a ∈ s, g a) := by
  unfold approx_agreement_structure at *
  rw [map_sum, map_sum]
  exact Finset.sum_congr rfl fun a _ => h a

omit [Fact p.Prime] in
private theorem ite_eq_of_lt {α : Type} {j : ℕ} (h : j ≤ m) (f : j < m + 1 → α) (g : α) :
    (if h' : j < m + 1 then f h' else g) = f (by omega) := by
  simp [show j < m + 1 by omega]

omit [Fact p.Prime] in
private theorem witt_polynomial_coeff {ι R : Type} [CommRing R] (l : ι) (j : ℕ) :
    (teichm_ller_lift p (fun _ : ι => m + 1) R l).coeff j =
      if h : j < m + 1 then X (R := R) (σ := tree_node_tree_pullback_submodule fun _ : ι => m + 1) ⟨(l, j), h⟩ else 0 := by
  simp only [teichm_ller_lift, WittVector.coeff_mk]

private theorem ghost_map_preserves_trunc {ι R T : Type} [CommRing R] [CommRing T] [Algebra R T]
    (η : valuation_ring_structure p ι T) (l : ι) :
    approx_agreement_structure m (WittVector.map (ev R (fun _ : ι => m + 1) η).toRingHom (teichm_ller_lift p _ R l)) (η l) := by
  rw [renaming_ext_iff]
  intro j hj
  rw [WittVector.map_coeff, witt_polynomial_coeff, ite_eq_of_lt hj]
  exact aeval_X _ _

private theorem ev_congr_of_trunc_eq {ι A R : Type} [CommRing R] [CommRing A] [Algebra R A]
    {z z' : valuation_ring_structure p ι A} (h : ∀ l, approx_agreement_structure m (z l) (z' l)) (Q : computable_with_exp_bound R fun _ : ι => m + 1) :
    ev R _ z Q = ev R _ z' Q := by
  simp only [ev]
  congr 1
  congr 1
  funext v
  exact renaming_ext_iff.1 (h v.1.1) v.1.2 (Nat.lt_succ_iff.1 v.2)

private theorem ev_naturality_x {ι K A B : Type} [CommRing K] [CommRing A] [CommRing B] [Algebra K A]
    [Algebra K B] (f : A →ₐ[K] B) (z : valuation_ring_structure p ι A) (Q : computable_with_exp_bound K fun _ : ι => m + 1) :
    f (ev K _ z Q) = ev K _ (fun l => WittVector.map (f : A →+* B) (z l)) Q := by
  simp only [ev, comp_aeval_apply, WittVector.map_coeff]
  rfl

omit [Fact p.Prime] in
private theorem ev_coeff_expand {ι μ S : Type} [CommRing S]
    (η : valuation_ring_structure p ι (computable_with_exp_bound S fun _ : μ => m + 1)) (P : computable_with_exp_bound S fun _ : ι => m + 1)
    (I : spanning_communicator_condition fun _ : μ => m + 1) :
    (ev S _ η P).coeff I =
      ∑ I' ∈ P.support, P.coeff I' * (ev S _ η (monomial I' 1)).coeff I := by
  conv_lhs => rw [P.as_sum]
  rw [map_sum, coeff_sum]
  refine Finset.sum_congr rfl fun I' _ => ?_
  rw [show monomial I' (P.coeff I') = C (P.coeff I') * monomial I' 1 by
    rw [C_mul_monomial, mul_one], map_mul]
  simp only [ev, aeval_C, algebraMap_eq, coeff_C_mul]

end section_name_19

section parameterized_hypothesis_scheme
variable (p : ℕ) [Fact p.Prime] (m : ℕ) {κ μ : Type} [Fintype μ]

private def row {S : Type} [CommRing S] (a : Matrix κ μ (WittVector p S)) (i : κ) :
    WittVector p (computable_with_exp_bound S fun _ : μ => m + 1) :=
  ∑ k, WittVector.map C (a i k) * teichm_ller_lift p (fun _ : μ => m + 1) S k

variable (K : Type) [Field K] (κ μ) in
private def change (I' : spanning_communicator_condition fun _ : κ => m + 1) (I : spanning_communicator_condition fun _ : μ => m + 1) :
    local_chart_data_theta_series_lie_algebra K (m + 1) (κ × μ) :=
  (ev K _ (row p m (Matrix.of fun i k => teichm_ller_lift p (fun _ : κ × μ => m + 1) K (i, k)))
    (monomial I' 1)).coeff I

variable {p m}

private theorem ev_change_eq_coeff_row {K S : Type} [Field K] [CommRing S] [Algebra K S]
    (a : Matrix κ μ (WittVector p S)) (I' : spanning_communicator_condition fun _ : κ => m + 1) (I : spanning_communicator_condition fun _ : μ => m + 1) :
    ev K _ (fun q : κ × μ => a q.1 q.2) (change p m κ μ K I' I) =
      (ev S _ (row p m a) (monomial I' 1)).coeff I := by
  set e := ev K _ (fun q : κ × μ => a q.1 q.2)
  set P := ev K (fun _ : κ => m + 1)
    (row p m (Matrix.of fun i k => teichm_ller_lift p (fun _ : κ × μ => m + 1) K (i, k))) (monomial I' 1)
  have hc : ((mapAlgHom e) P).coeff I = e (P.coeff I) := by
    rw [mapAlgHom_apply, coeff_map]
    rfl
  have h := ev_naturality_x (m := m) (mapAlgHom e)
    (row p m (Matrix.of fun i k => teichm_ller_lift p (fun _ : κ × μ => m + 1) K (i, k))) (monomial I' 1)
  rw [change, ← hc, h]
  have h2 : ev K (fun _ : κ => m + 1) (row p m a) (monomial I' 1) =
      ev S (fun _ : κ => m + 1) (row p m a) (monomial I' 1) := by
    simp only [ev, aeval_monomial, map_one, one_mul]
  rw [← h2]
  refine congrArg (fun P : computable_with_exp_bound S fun _ : μ => m + 1 => P.coeff I) (ev_congr_of_trunc_eq (fun i => ?_) _)
  simp only [row, map_sum, map_mul]
  refine approx_agreement_structure.G_sum _ fun k => approx_agreement_structure.mul ?_ ?_
  · rw [renaming_ext_iff]
    intro j hj
    simp only [WittVector.map_coeff, Matrix.of_apply]
    rw [witt_polynomial_coeff, ite_eq_of_lt hj]
    simp only [mapAlgHom_apply, map_C, RingHom.coe_coe]
    exact congrArg C (aeval_X _ _)
  · rw [renaming_ext_iff]
    intro j hj
    simp only [WittVector.map_coeff]
    rw [witt_polynomial_coeff, witt_polynomial_coeff, ite_eq_of_lt hj, ite_eq_of_lt hj]
    exact map_X (e : (computable_with_exp_bound K fun _ : κ × μ => m + 1) →+* S) _

private theorem matrix_mul_ev_row {K S ι : Type} [Field K] [CommRing S] [Algebra K S] [Fintype κ]
    (x : valuation_ring_structure p ι S) (ν : Matrix ι κ (WittVector p S)) (a : Matrix κ μ (WittVector p S))
    (Q : local_chart_data_theta_series_lie_algebra K (m + 1) ι) :
    edge_point p m x (ν * a) Q = ev S _ (row p m a) (edge_point p m x ν Q) := by
  rw [edge_point, edge_point, ← AlgHom.restrictScalars_apply K (ev S _ (row p m a)), ev_naturality_x]
  symm
  apply ev_congr_of_trunc_eq
  intro l
  simp only [map_add, map_sum, map_mul]
  refine approx_agreement_structure.trans (y := WittVector.map C (x l) + ∑ k, WittVector.map C (ν l k) * row p m a k)
    (approx_agreement_structure.add ?_ (approx_agreement_structure.G_sum _ fun k => approx_agreement_structure.mul ?_ ?_)) ?_
  · rw [renaming_ext_iff]; intro j _; simp [WittVector.map_coeff, ev]
  · rw [renaming_ext_iff]; intro j _; simp [WittVector.map_coeff, ev]
  · exact ghost_map_preserves_trunc (row p m a) k
  · rw [show WittVector.map C (x l) + ∑ k, WittVector.map C (ν l k) * row p m a k =
        WittVector.map C (x l) + ∑ k', WittVector.map C ((ν * a) l k') *
          teichm_ller_lift p (fun _ : μ => m + 1) S k' by
      simp only [row, Matrix.mul_apply, map_sum, map_mul, Finset.mul_sum, Finset.sum_mul, mul_assoc]
      rw [Finset.sum_comm]]
    rfl

private theorem ev_matrix_eq_row_shift {K S : Type} [Field K] [CommRing S] [Algebra K S]
    (x : valuation_ring_structure p κ S) (a : Matrix κ μ (WittVector p S)) (Q : local_chart_data_theta_series_lie_algebra K (m + 1) κ) :
    edge_point p m x a Q = ev S _ (row p m a) (shift p m x Q) := by
  rw [edge_point, shift, ← AlgHom.restrictScalars_apply K (ev S _ (row p m a)), ev_naturality_x]
  symm
  apply ev_congr_of_trunc_eq
  intro l
  simp only [Pi.add_apply, valuation_ring_structure.map, map_add]
  refine approx_agreement_structure.add ?_ ?_
  · rw [renaming_ext_iff]; intro j _; simp [WittVector.map_coeff, ev]
  · exact ghost_map_preserves_trunc (row p m a) l

end parameterized_hypothesis_scheme


section section_name_60
variable {p : ℕ} [Fact p.Prime] {m : ℕ}

private def convolution_identity_D {σ K : Type} [Field K] (w : σ → ℤ) (n : ℤ) : Submodule K (MvPolynomial σ K) :=
  restrictSupport K {b | Finsupp.weight w b ≤ n}

private theorem weight_submodule_monotone_witt_truncation_weight {σ K : Type} [Field K] (w : σ → ℤ) : Monotone (convolution_identity_D (K := K) w) :=
  fun _ _ h => by
    apply restrictSupport_mono
    exact fun _ hb => le_trans hb h

private theorem one_in_weight_zero_witt_truncation_weight {σ K : Type} [Field K] (w : σ → ℤ) :
    (1 : MvPolynomial σ K) ∈ convolution_identity_D w 0 := by
  rw [convolution_identity_D, mem_restrictSupport_iff]
  intro b hb
  rw [Finset.mem_coe, support_one, Finset.mem_singleton] at hb
  subst hb
  simp

private theorem weight_submodule_mul_le {σ K : Type} [Field K] (w : σ → ℤ) (a c : ℤ) :
    convolution_identity_D (K := K) w a * convolution_identity_D w c ≤ convolution_identity_D w (a + c) := by
  classical
  refine Submodule.mul_le.2 fun x hx y hy => ?_
  rw [convolution_identity_D, mem_restrictSupport_iff] at *
  intro b hb
  obtain ⟨u, hu, v, ratio_le_sum_cross, rfl⟩ := Finset.mem_add.1 (support_mul x y hb)
  simp only [Set.mem_ofPred_eq, map_add]
  exact add_le_add (hx hu) (hy ratio_le_sum_cross)

private theorem var_in_weight_submodule {σ K : Type} [Field K] (w : σ → ℤ) {n : ℤ} (s : σ) (h : w s ≤ n) :
    (X s : MvPolynomial σ K) ∈ convolution_identity_D w n := by
  rw [convolution_identity_D, mem_restrictSupport_iff, support_X]
  intro b hb
  rw [Finset.coe_singleton, Set.mem_singleton_iff] at hb
  subst hb
  simpa [Finsupp.weight_single] using h

private def filtration_data_structure_module_map_teichmuller {K S μ : Type} [Field K] [CommRing S] [Algebra K S] (Φ : ℤ → Submodule K S)
    (ω : (tree_node_tree_pullback_submodule fun _ : μ => m + 1) → ℤ) (γ : ℤ) (a : WittVector p (computable_with_exp_bound S fun _ : μ => m + 1)) : Prop :=
  ∀ j ≤ m, ∀ I, (a.coeff j).coeff I ∈ Φ (Finsupp.weight ω I - p ^ j * (γ - 2 * j))

private theorem witt_bound_sum {K S μ α : Type} [Field K] [CommRing S] [Algebra K S]
    {Φ : ℤ → Submodule K S} {ω : (tree_node_tree_pullback_submodule fun _ : μ => m + 1) → ℤ} {γ : ℤ}
    (height_sum_bound_root_of_unity_height : ∀ a b, filtration_data_structure_module_map_teichmuller (p := p) Φ ω γ a → filtration_data_structure_module_map_teichmuller Φ ω γ b → filtration_data_structure_module_map_teichmuller Φ ω γ (a + b))
    (s : Finset α) {f : α → WittVector p (computable_with_exp_bound S fun _ : μ => m + 1)} (h : ∀ k, filtration_data_structure_module_map_teichmuller Φ ω γ (f k)) :
    filtration_data_structure_module_map_teichmuller Φ ω γ (∑ k ∈ s, f k) := by
  classical
  induction s using Finset.induction_on with
  | empty => intro j _ I; simp
  | insert k s hk ih => rw [Finset.sum_insert hk]; exact height_sum_bound_root_of_unity_height _ _ (h k) ih

omit [Fact p.Prime] in
private theorem finsupp_weight_decomposition_witt_truncation_weight {ι : Type} [Fintype ι] [DecidableEq ι] (g : ℕ → ℤ) (s : ι → ℤ)
    (b : spanning_communicator_condition fun _ : ι => m + 1) :
    Finsupp.weight (fun v : tree_node_tree_pullback_submodule (fun _ : ι => m + 1) => (p : ℤ) ^ v.1.2 * (g v.1.2 + s v.1.1)) b =
      Finsupp.weight (fun v : tree_node_tree_pullback_submodule (fun _ : ι => m + 1) => (p : ℤ) ^ v.1.2 * g v.1.2) b +
        ∑ l, s l * (iterated_power_tower_bounded_height_finiteness p b l : ℤ) := by
  simp only [Finsupp.weight_eq_sum, iterated_power_tower_bounded_height_finiteness, smul_eq_mul, nsmul_eq_mul, Nat.cast_sum, Nat.cast_mul,
    Nat.cast_ite, Nat.cast_pow, Nat.cast_zero, Finset.mul_sum]
  rw [Finset.sum_comm (s := Finset.univ (α := ι)), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  ring

omit [Fact p.Prime] in
private theorem index_equals_weight_witt_vector_valuation_filtration_3_2 {κ : Type} [Finite κ] {Γ : ℕ} (hΓ : 2 * m ≤ Γ)
    (I : spanning_communicator_condition fun _ : κ => m + 1) :
    (index p m Γ I : ℤ) =
      Finsupp.weight
        (fun v : tree_node_tree_pullback_submodule (fun _ : κ => m + 1) => (p : ℤ) ^ v.1.2 * ((Γ : ℤ) - 2 * v.1.2)) I := by
  have := Fintype.ofFinite κ
  simp only [index, Finsupp.weight_eq_sum, smul_eq_mul, nsmul_eq_mul, Nat.cast_sum, Nat.cast_mul,
    Nat.cast_pow]
  refine Finset.sum_congr rfl fun v _ => ?_
  have ratio_le_sum_cross : v.1.2 < m + 1 := v.2
  rw [Nat.cast_sub (by omega)]
  push_cast
  ring

omit [Fact p.Prime] in
private theorem weight_double_factor_identity {ι : Type} [Finite ι] (b : spanning_communicator_condition fun _ : ι => m + 1) :
    2 * (Finsupp.weight (fun v : tree_node_tree_pullback_submodule (fun _ : ι => m + 1) => v.1.2 * p ^ v.1.2) b : ℤ) =
      Finsupp.weight
        (fun v : tree_node_tree_pullback_submodule (fun _ : ι => m + 1) => (p : ℤ) ^ v.1.2 * (2 * (v.1.2 : ℤ))) b := by
  have := Fintype.ofFinite ι
  simp only [Finsupp.weight_eq_sum, smul_eq_mul, nsmul_eq_mul, Nat.cast_sum, Nat.cast_mul,
    Nat.cast_pow, Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  ring

end section_name_60

section Main
variable {p : ℕ} [Fact p.Prime] {m : ℕ}

private theorem F_b_relation (hS : phase_map_structure_matrix_quadratic_forms_2) {K κ μ : Type} [Field K] [CharP K p] [Fintype κ] [Fintype μ]
    [DecidableEq κ] [DecidableEq μ] {Γ : ℕ} (hΓ : 2 * m ≤ Γ) (r : κ → ℤ) (c : μ → ℤ)
    (I' : spanning_communicator_condition fun _ : κ => m + 1) (I : spanning_communicator_condition fun _ : μ => m + 1) {b : spanning_communicator_condition fun _ : κ × μ => m + 1}
    (hb : b ∈ (change p m κ μ K I' I).support) :
    2 * (Finsupp.weight (fun v : tree_node_tree_pullback_submodule (fun _ : κ × μ => m + 1) => v.1.2 * p ^ v.1.2) b : ℤ) +
        ∑ i, r i * (((∑ k, iterated_power_tower_bounded_height_finiteness p b (i, k) : ℕ) : ℤ) - iterated_power_tower_bounded_height_finiteness p I' i) +
        ∑ k, c k * (((∑ i, iterated_power_tower_bounded_height_finiteness p b (i, k) : ℕ) : ℤ) - iterated_power_tower_bounded_height_finiteness p I k) ≤
      (index p m Γ I : ℤ) - index p m Γ I' := by
  have h := hS p m K (computable_with_exp_bound K fun _ : κ × μ => m + 1) μ
    (convolution_identity_D fun v : tree_node_tree_pullback_submodule (fun _ : κ × μ => m + 1) =>
      (p : ℤ) ^ v.1.2 * (2 * (v.1.2 : ℤ) + (r v.1.1.1 + c v.1.1.2)))
    (fun v : tree_node_tree_pullback_submodule (fun _ : μ => m + 1) => (p : ℤ) ^ v.1.2 * (((Γ : ℤ) - 2 * v.1.2) + c v.1.1))
    (weight_submodule_monotone_witt_truncation_weight _) (one_in_weight_zero_witt_truncation_weight _) (weight_submodule_mul_le _)
  dsimp only at h
  obtain ⟨height_sum_bound_root_of_unity_height, hmul, aeval_homogeneous_scaling_independence_valuation⟩ := h
  have hη : ∀ i, filtration_data_structure_module_map_teichmuller (p := p) (m := m)
      (convolution_identity_D (K := K) fun v : tree_node_tree_pullback_submodule (fun _ : κ × μ => m + 1) =>
        (p : ℤ) ^ v.1.2 * (2 * (v.1.2 : ℤ) + (r v.1.1.1 + c v.1.1.2)))
      (fun v : tree_node_tree_pullback_submodule (fun _ : μ => m + 1) => (p : ℤ) ^ v.1.2 * (((Γ : ℤ) - 2 * v.1.2) + c v.1.1))
      ((Γ : ℤ) - r i)
      (row p m (Matrix.of fun i k => teichm_ller_lift p (fun _ : κ × μ => m + 1) K (i, k)) i) := by
    intro i
    refine witt_bound_sum (fun a b ha hb => (height_sum_bound_root_of_unity_height _ a b ha hb).1) _ fun k => ?_
    have e : -(r i + c k) + ((Γ : ℤ) + c k) = Γ - r i := by ring
    rw [← e]
    refine hmul _ _ _ _ (fun j hj I => ?_) (fun j hj I => ?_)
    · rw [WittVector.map_coeff, Matrix.of_apply, witt_polynomial_coeff, ite_eq_of_lt hj]
      erw [coeff_C]
      split_ifs with h0
      · subst h0
        apply var_in_weight_submodule
        simp only [map_zero, zero_sub]
        apply le_of_eq
        ring
      · exact Submodule.zero_mem _
    · rw [witt_polynomial_coeff, ite_eq_of_lt hj]
      erw [coeff_X]
      split_ifs with h1
      · subst h1
        erw [Finsupp.weight_single, one_smul]
        convert one_in_weight_zero_witt_truncation_weight (K := K) _ using 2
        ring
      · exact Submodule.zero_mem _
  have hmem := aeval_homogeneous_scaling_independence_valuation κ (fun i => (Γ : ℤ) - r i) _ hη I' I
  have hbw := (mem_restrictSupport_iff _).1 hmem hb
  simp only [Set.mem_ofPred_eq] at hbw
  have e1 := finsupp_weight_decomposition_witt_truncation_weight (p := p) (m := m) (fun j => 2 * (j : ℤ))
    (fun q : κ × μ => r q.1 + c q.2) b
  have e2 := finsupp_weight_decomposition_witt_truncation_weight (p := p) (m := m) (fun j => (Γ : ℤ) - 2 * j) c I
  have phi_preserves_sum_condition := finsupp_weight_decomposition_witt_truncation_weight (p := p) (m := m) (fun j => (Γ : ℤ) - 2 * j) (fun i => -r i) I'
  have bounded_rational_projection_from_linear_map : (fun v : tree_node_tree_pullback_submodule (fun _ : κ => m + 1) =>
        (p : ℤ) ^ v.1.2 * ((Γ - r v.1.1) - 2 * (v.1.2 : ℤ))) =
      fun v => (p : ℤ) ^ v.1.2 * (((Γ : ℤ) - 2 * v.1.2) + -r v.1.1) := funext fun v => by ring
  dsimp only at e1 e2 phi_preserves_sum_condition
  rw [bounded_rational_projection_from_linear_map] at hbw
  rw [e1, e2, phi_preserves_sum_condition, ← index_equals_weight_witt_vector_valuation_filtration_3_2 hΓ, ← index_equals_weight_witt_vector_valuation_filtration_3_2 hΓ, ← weight_double_factor_identity] at hbw
  rw [Fintype.sum_prod_type] at hbw
  simp only [add_mul, Finset.sum_add_distrib, neg_mul, Finset.sum_neg_distrib] at hbw
  simp only [mul_sub, Finset.sum_sub_distrib, Nat.cast_sum, Finset.mul_sum]
  rw [Finset.sum_comm (f := fun k i => c k * (iterated_power_tower_bounded_height_finiteness p b (i, k) : ℤ))]
  linarith

end Main

end witt_truncation_weight

open witt_truncation_weight in
theorem main_theorem_58 : witt_truncation_weight := by
  intro hS p _ m Γ K κ μ _ _ _ _ _ _ hΓ
  refine ⟨change p m κ μ K, fun I' I b hb => ?_,
    fun S _ _ a I => ⟨fun ι x ν Q => ?_, fun x Q => ?_⟩⟩
  · have h0 := F_b_relation hS hΓ 0 0 I' I hb
    simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero] at h0
    have hn : (0 : ℤ) ≤ index p m Γ I' := Nat.cast_nonneg _
    have hw : (0 : ℤ) ≤
        (Finsupp.weight (fun v : tree_node_tree_pullback_submodule (fun _ : κ × μ => m + 1) => v.1.2 * p ^ v.1.2) b : ℕ) :=
      Nat.cast_nonneg _
    refine ⟨fun i0 => ?_, fun var_index_eq => ?_, by omega⟩
    · have hp := F_b_relation hS hΓ (fun i => if i = i0 then (index p m Γ I : ℤ) + 1 else 0) 0 I' I hb
      have hm := F_b_relation hS hΓ (fun i => if i = i0 then -((index p m Γ I : ℤ) + 1) else 0) 0 I' I hb
      simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Pi.zero_apply,
        Finset.sum_const_zero, add_zero] at hp hm
      have : ((∑ k, iterated_power_tower_bounded_height_finiteness p b (i0, k) : ℕ) : ℤ) = iterated_power_tower_bounded_height_finiteness p I' i0 := by
        by_contra kernel_nonzero
        rcases lt_or_gt_of_ne kernel_nonzero with h | h <;> nlinarith
      exact_mod_cast this
    · have hp := F_b_relation hS hΓ 0 (fun k => if k = var_index_eq then (index p m Γ I : ℤ) + 1 else 0) I' I hb
      have hm := F_b_relation hS hΓ 0 (fun k => if k = var_index_eq then -((index p m Γ I : ℤ) + 1) else 0) I' I hb
      simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Pi.zero_apply,
        Finset.sum_const_zero, add_zero] at hp hm
      have : ((∑ i, iterated_power_tower_bounded_height_finiteness p b (i, var_index_eq) : ℕ) : ℤ) = iterated_power_tower_bounded_height_finiteness p I var_index_eq := by
        by_contra kernel_nonzero
        rcases lt_or_gt_of_ne kernel_nonzero with h | h <;> nlinarith
      exact_mod_cast this
  · rw [matrix_mul_ev_row, ev_coeff_expand]
    exact Finset.sum_congr rfl fun I' _ => by rw [ev_change_eq_coeff_row]
  · rw [ev_matrix_eq_row_shift, ev_coeff_expand]
    exact Finset.sum_congr rfl fun I' _ => by rw [ev_change_eq_coeff_row]

end bounded_height_framework_2.witt_vector_valuation_filtration
