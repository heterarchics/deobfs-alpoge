import Proofs.orthogonal_idempotent_decomp

open entropy_decomposition_determinant entropy_decomposition_determinant.finite_strict_complete_distance entropy_decomposition_determinant.matroid_structure_entropy_decomposition_determinant_2
open entropy_decomposition_determinant.module_map_teichmuller.unitary_approximation_setup (peirce_condition lie_algebra_compatibility gen_set_at_j)
open entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions (spanning_communicator_condition tree_node_tree_pullback_submodule computable_with_exp_bound weighted_finsupp_weight_graded_ideal_witt_constructions indicator_function_graded_ideal_witt_constructions)

noncomputable section
namespace bounded_height_framework_2.power_of_two_bounds_2.idempotent_and_weight_bounds

section short_element_data
variable {p : ℕ} [Fact p.Prime] {ι : Type} [DecidableEq ι] {dep : ι → ℕ}
  (Z : algebraic_framework p dep) (h : ℕ)

abbrev add_monoid_algebra_abbrev : Type := AddMonoidAlgebra Z.N.tomatroid_structure_entropy_decomposition_determinant_2.algEndoSubalgebra (spanning_communicator_condition dep)

abbrev single_zero_ring_hom : Z.N.tomatroid_structure_entropy_decomposition_determinant_2.algEndoSubalgebra →+* add_monoid_algebra_abbrev Z := AddMonoidAlgebra.singleZeroRingHom

theorem single_zero_eq_single (f : Z.N.tomatroid_structure_entropy_decomposition_determinant_2.algEndoSubalgebra) :
    single_zero_ring_hom Z f = AddMonoidAlgebra.single 0 f := rfl

def var_as_single (β : tree_node_tree_pullback_submodule dep) : add_monoid_algebra_abbrev Z := AddMonoidAlgebra.single (Finsupp.single β 1) 1

def total_degree_idempotent_and_weight_bounds (β : tree_node_tree_pullback_submodule dep) : Z.N.tomatroid_structure_entropy_decomposition_determinant_2.algEndoSubalgebra := ∑ s ∈ (Z.r β).support, Z.r β s

def slice (β : tree_node_tree_pullback_submodule dep) (v : ℕ) : Z.N.tomatroid_structure_entropy_decomposition_determinant_2.algEndoSubalgebra := Z.G.probability_x {t | t β = v}

def weighted_power_bound_idempotent_and_weight_bounds (p h : ℕ) (β : tree_node_tree_pullback_submodule dep) : ℕ := p ^ β.1.2 * h

def weighted_expansion (β : tree_node_tree_pullback_submodule dep) : add_monoid_algebra_abbrev Z :=
  ∑ v ∈ Finset.range (weighted_power_bound_idempotent_and_weight_bounds p h β + 1), (var_as_single Z β - single_zero_ring_hom Z (total_degree_idempotent_and_weight_bounds Z β)) ^ v *
    single_zero_ring_hom Z (Z.ν β ^ (weighted_power_bound_idempotent_and_weight_bounds p h β - v) * slice Z β v)

def standard_expansion (β : tree_node_tree_pullback_submodule dep) : add_monoid_algebra_abbrev Z :=
  ∑ v ∈ Finset.range (weighted_power_bound_idempotent_and_weight_bounds p h β + 1), var_as_single Z β ^ v *
    single_zero_ring_hom Z (Z.ν β ^ (weighted_power_bound_idempotent_and_weight_bounds p h β - v) * slice Z β v)

def list_prod_x (F : tree_node_tree_pullback_submodule dep → add_monoid_algebra_abbrev Z) : List (tree_node_tree_pullback_submodule dep) → add_monoid_algebra_abbrev Z
  | [] => 1
  | β :: l => list_prod_x F l * F β

theorem degree_decomposition_idempotent_and_weight_bounds (β : tree_node_tree_pullback_submodule dep) : Z.ϱ (MvPolynomial.X β) = Z.ν β + total_degree_idempotent_and_weight_bounds Z β := by
  rw [Z.generator β, total_degree_idempotent_and_weight_bounds, Finsupp.sum]

theorem support_component_order {β : tree_node_tree_pullback_submodule dep} {s : spanning_communicator_condition dep} (hs : s ∈ (Z.r β).support) {γ : tree_node_tree_pullback_submodule dep}
    (hγ : γ ∈ s.support) : β.1.2 < γ.1.2 :=
  ((Z.support_coefficient β s hs).1 γ hγ).2

theorem support_vanishing_high_index {β j : tree_node_tree_pullback_submodule dep} (hj : j.1.2 ≤ β.1.2) {s : spanning_communicator_condition dep}
    (hs : s ∈ (Z.r β).support) : s j = 0 :=
  Finsupp.notMem_support_iff.1 fun hjs => absurd hj (not_le.2 (support_component_order Z hs hjs))

theorem valuation_single_power (β : tree_node_tree_pullback_submodule dep) (n : ℕ) : ext_compatibility_structure Z.G (Z.ν β ^ n) (Pi.single β n) := by
  have e : n • (Pi.single β 1 : tree_node_tree_pullback_submodule dep → ℕ) = Pi.single β n := by
    ext γ; by_cases hγ : γ = β <;> simp [hγ]
  simpa [e] using ext_compatibility_structure.pow Z.G (Z.existence_of_bilinear_forms β) n

theorem distinct_valuation_slice_commute {j k : tree_node_tree_pullback_submodule dep} (hjk : j ≠ k) (n v : ℕ) :
    Commute (Z.ν k ^ n) (slice Z j v) :=
  intertwines_shift_commutes_fixed_set Z.G (valuation_single_power Z k n) fun t => by simp [hjk]

theorem vanishing_r_slice_commute (k : tree_node_tree_pullback_submodule dep) {s : spanning_communicator_condition dep} {j : tree_node_tree_pullback_submodule dep} (hsj : s j = 0) (v : ℕ) :
    Commute (Z.r k s) (slice Z j v) :=
  intertwines_shift_commutes_fixed_set Z.G (Z.commute_pi_mul k s) fun t => by simp [hsj]

theorem total_degree_slice_commute {k j : tree_node_tree_pullback_submodule dep} (hj : j.1.2 ≤ k.1.2) (v : ℕ) :
    Commute (total_degree_idempotent_and_weight_bounds Z k) (slice Z j v) :=
  Commute.sum_left _ _ _ fun _ hs => vanishing_r_slice_commute Z k (support_vanishing_high_index Z hj hs) v

theorem total_degree_valuation_power_commute (k j : tree_node_tree_pullback_submodule dep) (n : ℕ) : Commute (total_degree_idempotent_and_weight_bounds Z k) (Z.ν j ^ n) :=
  Commute.sum_left _ _ _ fun s _ => ((Z.commute j k 0 s).2.1.symm).pow_right n

theorem total_degree_pair_commute (k j : tree_node_tree_pullback_submodule dep) : Commute (total_degree_idempotent_and_weight_bounds Z k) (total_degree_idempotent_and_weight_bounds Z j) :=
  Commute.sum_left _ _ _ fun s _ => Commute.sum_right _ _ _ fun s' _ => (Z.commute k j s s').2.2

theorem base_element_commutes_all (β : tree_node_tree_pullback_submodule dep) (F : add_monoid_algebra_abbrev Z) : Commute (var_as_single Z β) F :=
  AddMonoidAlgebra.single_commute (fun _ => AddCommute.all _ _) (fun _ => Commute.one_left _) F

theorem commute_divided_power_and_x_generator {j k : tree_node_tree_pullback_submodule dep} (hjk : j ≠ k) (hj : j.1.2 ≤ k.1.2) :
    Commute (weighted_expansion Z h j) (single_zero_ring_hom Z (Z.ϱ (MvPolynomial.X k))) := by
  rw [degree_decomposition_idempotent_and_weight_bounds]
  refine Commute.sum_left _ _ _ fun v _ => Commute.mul_left ?_ ((Commute.mul_left ?_ ?_).map _)
  · refine Commute.pow_left (Commute.sub_left (base_element_commutes_all Z j _) (Commute.map ?_ _)) v
    exact Commute.add_right (by simpa using total_degree_valuation_power_commute Z j k 1) (total_degree_pair_commute Z j k)
  · exact Commute.add_right ((Z.commute j k 0 0).1.pow_left _) (total_degree_valuation_power_commute Z k j _).symm
  · exact Commute.add_right (by simpa using (distinct_valuation_slice_commute Z hjk 1 v).symm)
      (total_degree_slice_commute Z hj v).symm

theorem slice_mul_nu_identity (β : tree_node_tree_pullback_submodule dep) (v : ℕ) :
    slice Z β v * Z.ν β = Z.ν β * Z.G.probability_x {t | t β + 1 = v} := by
  rw [slice, intertwines_shift_rewrites_fixed_set Z.G (Z.existence_of_bilinear_forms β)]
  congr 2
  ext t; simp

theorem divided_power_x_commute_relation (β : tree_node_tree_pullback_submodule dep) :
    weighted_expansion Z h β * single_zero_ring_hom Z (Z.ϱ (MvPolynomial.X β)) = var_as_single Z β * weighted_expansion Z h β -
      (var_as_single Z β - single_zero_ring_hom Z (total_degree_idempotent_and_weight_bounds Z β)) ^ (weighted_power_bound_idempotent_and_weight_bounds p h β + 1) *
        single_zero_ring_hom Z (slice Z β (weighted_power_bound_idempotent_and_weight_bounds p h β)) := by
  set A := var_as_single Z β - single_zero_ring_hom Z (total_degree_idempotent_and_weight_bounds Z β) with hA
  set T := weighted_power_bound_idempotent_and_weight_bounds p h β
  have h_prod_bound : Commute (single_zero_ring_hom Z (total_degree_idempotent_and_weight_bounds Z β)) (weighted_expansion Z h β) := by
    refine Commute.sum_right _ _ _ fun v _ => Commute.mul_right ?_ ((Commute.mul_right ?_ ?_).map _)
    · exact Commute.pow_right (Commute.sub_right (base_element_commutes_all Z β _).symm (Commute.refl _)) v
    · exact total_degree_valuation_power_commute Z β β _
    · exact total_degree_slice_commute Z le_rfl v
  have norm_sq_eq_4 : weighted_expansion Z h β * single_zero_ring_hom Z (Z.ν β) =
      A * weighted_expansion Z h β - A ^ (T + 1) * single_zero_ring_hom Z (slice Z β T) := by
    simp only [weighted_expansion, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_range_succ', Finset.sum_range_succ]
    have h0 : A ^ 0 * single_zero_ring_hom Z (Z.ν β ^ (T - 0) * slice Z β 0) * single_zero_ring_hom Z (Z.ν β) = 0 := by
      rw [mul_assoc, ← map_mul, mul_assoc, slice_mul_nu_identity]
      simp [idempotent_empty_set_is_zero]
    have hT : A * (A ^ T * single_zero_ring_hom Z (Z.ν β ^ (T - T) * slice Z β T)) =
        A ^ (T + 1) * single_zero_ring_hom Z (slice Z β T) := by
      rw [Nat.sub_self, pow_zero, one_mul, ← mul_assoc, ← pow_succ']
    rw [h0, add_zero, hT, add_sub_cancel_right]
    refine Finset.sum_congr rfl fun u hu => ?_
    have e : T - (u + 1) + 1 = T - u := by have := Finset.mem_range.1 hu; omega
    calc A ^ (u + 1) * single_zero_ring_hom Z (Z.ν β ^ (T - (u + 1)) * slice Z β (u + 1)) *
          single_zero_ring_hom Z (Z.ν β)
        = A ^ (u + 1) * single_zero_ring_hom Z (Z.ν β ^ (T - (u + 1)) * (slice Z β (u + 1) * Z.ν β)) := by
          rw [mul_assoc, ← map_mul, mul_assoc]
      _ = A ^ (u + 1) * single_zero_ring_hom Z (Z.ν β ^ (T - u) * slice Z β u) := by
          rw [slice_mul_nu_identity, ← mul_assoc, ← pow_succ, e, slice]
          simp
      _ = A * (A ^ u * single_zero_ring_hom Z (Z.ν β ^ (T - u) * slice Z β u)) := by
          rw [pow_succ', mul_assoc]
  rw [degree_decomposition_idempotent_and_weight_bounds, map_add, mul_add, norm_sq_eq_4, ← h_prod_bound.eq, hA]
  noncomm_ring

theorem prod_list_append_reversal (F : tree_node_tree_pullback_submodule dep → add_monoid_algebra_abbrev Z) (l₁ l₂ : List (tree_node_tree_pullback_submodule dep)) :
    list_prod_x Z F (l₁ ++ l₂) = list_prod_x Z F l₂ * list_prod_x Z F l₁ := by
  induction l₁ with
  | nil => simp [list_prod_x]
  | cons β l ih => simp [list_prod_x, ih, mul_assoc]

theorem prod_commute_element (F : tree_node_tree_pullback_submodule dep → add_monoid_algebra_abbrev Z) (x : add_monoid_algebra_abbrev Z) (l : List (tree_node_tree_pullback_submodule dep))
    (hl : ∀ j ∈ l, Commute (F j) x) : Commute (list_prod_x Z F l) x := by
  induction l with
  | nil => exact Commute.one_left x
  | cons β l ih => exact (ih fun j hj => hl j (by simp [hj])).mul_left (hl β (by simp))

def prod_nu_pow (l : List (tree_node_tree_pullback_submodule dep)) (x : tree_node_tree_pullback_submodule dep → ℕ) : Z.N.tomatroid_structure_entropy_decomposition_determinant_2.algEndoSubalgebra :=
  (l.map fun β => Z.ν β ^ x β).prod

def finsupp_single_sum (l : List (tree_node_tree_pullback_submodule dep)) (x : tree_node_tree_pullback_submodule dep → ℕ) : spanning_communicator_condition dep :=
  (l.map fun β => Finsupp.single β (x β)).sum

theorem commute_nu_powers (β γ : tree_node_tree_pullback_submodule dep) (m n : ℕ) : Commute (Z.ν β ^ m) (Z.ν γ ^ n) :=
  ((Z.commute β γ 0 0).1.pow_left m).pow_right n

theorem prod_nu_pow_add_exponents (l : List (tree_node_tree_pullback_submodule dep)) (x y : tree_node_tree_pullback_submodule dep → ℕ) :
    prod_nu_pow Z l (x + y) = prod_nu_pow Z l x * prod_nu_pow Z l y := by
  induction l with
  | nil => simp [prod_nu_pow]
  | cons β l ih =>
    simp only [prod_nu_pow, List.map_cons, List.prod_cons] at ih ⊢
    have hc : Commute (Z.ν β ^ y β) (l.map fun γ => Z.ν γ ^ x γ).prod :=
      Commute.list_prod_right _ _ fun g hg => by
        obtain ⟨γ, -, rfl⟩ := List.mem_map.1 hg
        exact commute_nu_powers Z β γ _ _
    rw [ih, Pi.add_apply, pow_add, mul_assoc, ← mul_assoc (Z.ν β ^ y β), hc.eq]
    simp only [mul_assoc]

theorem prod_nu_pow_perm_invariant {l₁ l₂ : List (tree_node_tree_pullback_submodule dep)} (hl : l₁.Perm l₂) (x : tree_node_tree_pullback_submodule dep → ℕ) :
    prod_nu_pow Z l₁ x = prod_nu_pow Z l₂ x :=
  (hl.map _).prod_eq' (List.pairwise_map.2 (List.pairwise_of_forall fun β γ =>
    commute_nu_powers Z β γ _ _))

theorem prod_nu_pow_divisibility (l : List (tree_node_tree_pullback_submodule dep)) (x : tree_node_tree_pullback_submodule dep → ℕ) :
    ∃ δ, ext_compatibility_structure Z.G (prod_nu_pow Z l x) δ := by
  induction l with
  | nil => exact ⟨0, fun t => by simp [prod_nu_pow]⟩
  | cons β l ih =>
    obtain ⟨δ, hδ⟩ := ih
    exact ⟨δ + Pi.single β (x β), show ext_compatibility_structure Z.G (Z.ν β ^ x β * prod_nu_pow Z l x) _ from
      (valuation_single_power Z β (x β)).mul Z.G hδ⟩

theorem commute_single_nu_pow_and_divided_power {β γ : tree_node_tree_pullback_submodule dep} (h_beta_eq_gamma : β ≠ γ) (m : spanning_communicator_condition dep) (k : ℕ) :
    Commute (AddMonoidAlgebra.single m (Z.ν β ^ k)) (standard_expansion Z h γ) := by
  refine Commute.sum_right _ _ _ fun v _ => Commute.mul_right ?_ ?_
  · exact ((base_element_commutes_all Z γ _).symm).pow_right v
  · rw [single_zero_eq_single]
    exact AddMonoidAlgebra.single_commute_single (AddCommute.all _ _)
      ((commute_nu_powers Z β γ _ _).mul_right (distinct_valuation_slice_commute Z h_beta_eq_gamma.symm k v))

theorem divided_power_pi_single_commute (β : tree_node_tree_pullback_submodule dep) (u : tree_node_tree_pullback_submodule dep → ℕ) :
    standard_expansion Z h β * single_zero_ring_hom Z (Z.G.π u) = if u β ≤ weighted_power_bound_idempotent_and_weight_bounds p h β then
      AddMonoidAlgebra.single (Finsupp.single β (u β)) (Z.ν β ^ (weighted_power_bound_idempotent_and_weight_bounds p h β - u β)) *
        single_zero_ring_hom Z (Z.G.π u) else 0 := by
  classical
  have log_height_bound_2 : ∀ v, var_as_single Z β ^ v * single_zero_ring_hom Z (Z.ν β ^ (weighted_power_bound_idempotent_and_weight_bounds p h β - v) * slice Z β v) *
      single_zero_ring_hom Z (Z.G.π u) = if u β = v then AddMonoidAlgebra.single (Finsupp.single β (u β))
        (Z.ν β ^ (weighted_power_bound_idempotent_and_weight_bounds p h β - u β)) * single_zero_ring_hom Z (Z.G.π u) else 0 := by
    intro v
    rw [mul_assoc, ← map_mul, mul_assoc, slice, indicator_mul_orthogonal_idempotent]
    by_cases ratio_le_sum_cross : u β = v
    · subst ratio_le_sum_cross
      simp only [Set.mem_ofPred_eq, ite_true, var_as_single, AddMonoidAlgebra.single_pow, one_pow,
        single_zero_eq_single, AddMonoidAlgebra.single_mul_single, add_zero, one_mul]
      simp
    · simp [ratio_le_sum_cross]
  rw [standard_expansion, Finset.sum_mul]
  simp only [log_height_bound_2]
  rw [Finset.sum_ite_eq]
  simp only [Finset.mem_range, Nat.lt_succ_iff]

theorem prod_divided_power_pi_commute (u : tree_node_tree_pullback_submodule dep → ℕ) (l : List (tree_node_tree_pullback_submodule dep)) (hl : l.Nodup) :
    list_prod_x Z (standard_expansion Z h) l * single_zero_ring_hom Z (Z.G.π u) =
      if ∀ β ∈ l, u β ≤ weighted_power_bound_idempotent_and_weight_bounds p h β then AddMonoidAlgebra.single (finsupp_single_sum l u)
        (prod_nu_pow Z l fun β => weighted_power_bound_idempotent_and_weight_bounds p h β - u β) * single_zero_ring_hom Z (Z.G.π u) else 0 := by
  induction l with
  | nil => simp [list_prod_x, finsupp_single_sum, prod_nu_pow, AddMonoidAlgebra.one_def]
  | cons β l ih =>
    rw [List.nodup_cons] at hl
    rw [list_prod_x, mul_assoc, divided_power_pi_single_commute]
    by_cases hβ : u β ≤ weighted_power_bound_idempotent_and_weight_bounds p h β
    · rw [ite_eq_left hβ]
      have hc := prod_commute_element Z (standard_expansion Z h)
        (AddMonoidAlgebra.single (Finsupp.single β (u β)) (Z.ν β ^ (weighted_power_bound_idempotent_and_weight_bounds p h β - u β))) l
        fun γ hγ => (commute_single_nu_pow_and_divided_power Z h (β := β) (γ := γ)
          (fun e => hl.1 (e ▸ hγ)) _ _).symm
      rw [← mul_assoc, hc.eq, mul_assoc, ih hl.2]
      by_cases h_prod_bound : ∀ γ ∈ l, u γ ≤ weighted_power_bound_idempotent_and_weight_bounds p h γ
      · have cubic_diophantine_bound_for_helper_fn : ∀ γ ∈ β :: l, u γ ≤ weighted_power_bound_idempotent_and_weight_bounds p h γ := fun γ hγ => by
          rcases List.mem_cons.1 hγ with rfl | hγ
          exacts [hβ, h_prod_bound γ hγ]
        rw [ite_eq_left h_prod_bound, ite_eq_left cubic_diophantine_bound_for_helper_fn, ← mul_assoc, AddMonoidAlgebra.single_mul_single]
        simp [finsupp_single_sum, prod_nu_pow]
      · rw [ite_eq_right h_prod_bound, ite_eq_right fun h' => h_prod_bound fun γ hγ => h' γ (by simp [hγ]),
          mul_zero]
    · rw [ite_eq_right hβ, mul_zero, ite_eq_right fun h' => hβ (h' β (by simp))]

variable [Fintype ι]
def fin_curry_equiv (dep : ι → ℕ) : List (tree_node_tree_pullback_submodule dep) :=
  (Finset.univ : Finset (tree_node_tree_pullback_submodule dep)).toList.mergeSort fun a b => decide (a.1.2 ≤ b.1.2)

def dual_pairing_element : add_monoid_algebra_abbrev Z := list_prod_x Z (weighted_expansion Z h) (fin_curry_equiv dep)

omit [DecidableEq ι] in
theorem sorted_list_is_perm_of_univ : (fin_curry_equiv dep).Perm (Finset.univ : Finset (tree_node_tree_pullback_submodule dep)).toList :=
  List.mergeSort_perm _ _

omit [DecidableEq ι] in
theorem sorted_list_nodup : (fin_curry_equiv dep).Nodup := sorted_list_is_perm_of_univ.nodup_iff.2 (Finset.nodup_toList _)

omit [DecidableEq ι] in
theorem sorted_list_mem (β : tree_node_tree_pullback_submodule dep) : β ∈ fin_curry_equiv dep :=
  sorted_list_is_perm_of_univ.mem_iff.2 (Finset.mem_toList.2 (Finset.mem_univ _))

omit [DecidableEq ι] in
theorem sorted_list_pairwise_le : (fin_curry_equiv dep).Pairwise fun a b => a.1.2 ≤ b.1.2 := by
  have := List.pairwise_mergeSort (le := fun a b : tree_node_tree_pullback_submodule dep => decide (a.1.2 ≤ b.1.2))
    (fun a b c hab hbc => by simp only [decide_eq_true_eq] at *; omega)
    (fun a b => by simp only [Bool.or_eq_true, decide_eq_true_eq]; omega)
    (Finset.univ : Finset (tree_node_tree_pullback_submodule dep)).toList
  unfold fin_curry_equiv
  simpa using this

theorem sorted_list_toFinset_eq_univ : (fin_curry_equiv dep).toFinset = Finset.univ := by
  ext β; simp [sorted_list_mem]


def weight_fn (p : ℕ) (β : tree_node_tree_pullback_submodule dep) : ι → ℝ := fun l => indicator_function_graded_ideal_witt_constructions {l} β.1.1 / (p : ℝ) ^ β.1.2

omit [Fintype ι] in
theorem support_disjoint_from_insert {β : tree_node_tree_pullback_submodule dep} {S : Finset (tree_node_tree_pullback_submodule dep)} (hS : ∀ γ ∈ S, γ.1.2 ≤ β.1.2)
    {s : spanning_communicator_condition dep} (hs : s ∈ (Z.r β).support) : ∀ γ ∈ s.support, γ ∉ insert β S := by
  intro γ hγ hmem
  have hlt := support_component_order Z hs hγ
  rcases Finset.mem_insert.1 hmem with rfl | hmem
  · exact lt_irrefl _ hlt
  · exact absurd (hS γ hmem) (not_le.2 hlt)

section h_section_32
variable {V : Type} [AddCommGroup V] [PartialOrder V] [IsOrderedAddMonoid V] (wt : tree_node_tree_pullback_submodule dep → V)

theorem filtration_step_single_element (β : tree_node_tree_pullback_submodule dep) (S : Finset (tree_node_tree_pullback_submodule dep)) :
    weight_bound_idempotent_and_weight_bounds Z.G wt (complement_weight_sum_idempotent_and_weight_bounds wt S) (complement_weight_sum_idempotent_and_weight_bounds wt S) (var_as_single Z β) (wt β) :=
  weight_single_basis_element β

theorem filtration_step_weight_bound {β : tree_node_tree_pullback_submodule dep} {S : Finset (tree_node_tree_pullback_submodule dep)}
    (hS : ∀ s ∈ (Z.r β).support, ∀ γ ∈ s.support, γ ∉ S) {x : V}
    (hx : ∀ s ∈ (Z.r β).support, x ≤ Finsupp.weight wt s) :
    weight_bound_idempotent_and_weight_bounds Z.G wt (complement_weight_sum_idempotent_and_weight_bounds wt S) (complement_weight_sum_idempotent_and_weight_bounds wt S) (single_zero_ring_hom Z (total_degree_idempotent_and_weight_bounds Z β)) x := by
  rw [total_degree_idempotent_and_weight_bounds, map_sum]
  refine weight_bound_finset_sum_idempotent_and_weight_bounds _ fun s hs => ?_
  rw [single_zero_eq_single]
  refine weight_single_of_shifted_bound (Z.commute_pi_mul β s) fun t => ?_
  rw [complement_weight_sum_add_finsupp wt s (hS s hs)]
  gcongr
  exact hx s hs

theorem filtration_step_powerslice {β : tree_node_tree_pullback_submodule dep} {S : Finset (tree_node_tree_pullback_submodule dep)} (hβ : β ∉ S) (k v : ℕ) :
    weight_bound_idempotent_and_weight_bounds Z.G wt (complement_weight_sum_idempotent_and_weight_bounds wt S) (complement_weight_sum_idempotent_and_weight_bounds wt (insert β S))
      (single_zero_ring_hom Z (Z.ν β ^ k * slice Z β v)) (-(v • wt β)) := by
  rw [map_mul]
  have h₁ : weight_bound_idempotent_and_weight_bounds Z.G wt (complement_weight_sum_idempotent_and_weight_bounds wt (insert β S)) (complement_weight_sum_idempotent_and_weight_bounds wt (insert β S))
      (single_zero_ring_hom Z (Z.ν β ^ k)) 0 := by
    rw [single_zero_eq_single]
    exact weight_single_of_shifted_bound (valuation_single_power Z β k) fun t => by
      rw [complement_weight_sum_in_set_unchanged wt (Finset.mem_insert_self β S), add_zero]
  have h₂ : weight_bound_idempotent_and_weight_bounds Z.G wt (complement_weight_sum_idempotent_and_weight_bounds wt S) (complement_weight_sum_idempotent_and_weight_bounds wt (insert β S))
      (single_zero_ring_hom Z (slice Z β v)) (-(v • wt β)) := by
    rw [single_zero_eq_single, slice]
    exact weight_single_of_set_bound fun t ht => by
      rw [complement_weight_sum_insert wt hβ, show t β = v from ht, sub_eq_add_neg]
  exact (h₁.mul h₂).mono (le_of_eq (add_zero _).symm)

theorem filtration_step_h_element {β : tree_node_tree_pullback_submodule dep}
    (hwt : ∀ s ∈ (Z.r β).support, wt β ≤ Finsupp.weight wt s) {S : Finset (tree_node_tree_pullback_submodule dep)}
    (hβ : β ∉ S) (hS : ∀ γ ∈ S, γ.1.2 ≤ β.1.2) :
    weight_bound_idempotent_and_weight_bounds Z.G wt (complement_weight_sum_idempotent_and_weight_bounds wt S) (complement_weight_sum_idempotent_and_weight_bounds wt (insert β S)) (weighted_expansion Z h β) 0 := by
  have hA := (filtration_step_single_element Z wt β (insert β S)).sub_2
    (filtration_step_weight_bound Z wt (fun s hs => support_disjoint_from_insert Z hS hs) hwt)
  refine weight_bound_finset_sum_idempotent_and_weight_bounds _ fun v _ => ((hA.pow v).mul (filtration_step_powerslice Z wt hβ _ v)).mono
    (le_of_eq ?_)
  simp

theorem filtration_step_h_prime_element (β : tree_node_tree_pullback_submodule dep) {S : Finset (tree_node_tree_pullback_submodule dep)} (hβ : β ∉ S) :
    weight_bound_idempotent_and_weight_bounds Z.G wt (complement_weight_sum_idempotent_and_weight_bounds wt S) (complement_weight_sum_idempotent_and_weight_bounds wt (insert β S)) (standard_expansion Z h β) 0 :=
  weight_bound_finset_sum_idempotent_and_weight_bounds _ fun v _ => (((filtration_step_single_element Z wt β (insert β S)).pow v).mul
    (filtration_step_powerslice Z wt hβ _ v)).mono (le_of_eq (by simp))

theorem filtration_step_difference {β : tree_node_tree_pullback_submodule dep} (hpos : 0 ≤ wt β)
    (hwt : ∀ s ∈ (Z.r β).support, wt β + wt β ≤ Finsupp.weight wt s) {S : Finset (tree_node_tree_pullback_submodule dep)}
    (hβ : β ∉ S) (hS : ∀ γ ∈ S, γ.1.2 ≤ β.1.2) :
    weight_bound_idempotent_and_weight_bounds Z.G wt (complement_weight_sum_idempotent_and_weight_bounds wt S) (complement_weight_sum_idempotent_and_weight_bounds wt (insert β S))
      (weighted_expansion Z h β - standard_expansion Z h β) (wt β) := by
  have hd := fun s hs => support_disjoint_from_insert Z hS (β := β) (s := s) hs
  have hB := filtration_step_single_element Z wt β (insert β S)
  have hA := hB.sub_2 (filtration_step_weight_bound Z wt hd fun s hs =>
    (le_add_of_nonneg_left hpos).trans (hwt s hs))
  have hAB : weight_bound_idempotent_and_weight_bounds Z.G wt (complement_weight_sum_idempotent_and_weight_bounds wt (insert β S)) (complement_weight_sum_idempotent_and_weight_bounds wt (insert β S))
      (var_as_single Z β - single_zero_ring_hom Z (total_degree_idempotent_and_weight_bounds Z β) - var_as_single Z β) (wt β + wt β) := by
    rw [sub_sub_cancel_left, ← zero_sub]
    exact weight_bound_zero.sub_2 (filtration_step_weight_bound Z wt hd hwt)
  rw [weighted_expansion, standard_expansion, ← Finset.sum_sub_distrib]
  refine weight_bound_finset_sum_idempotent_and_weight_bounds _ fun v _ => ?_
  rw [← sub_mul]
  refine ((hA.weight_pow_sub_pow hB hAB v).mul (filtration_step_powerslice Z wt hβ _ v)).mono (le_of_eq ?_)
  rw [add_smul, one_smul]
  abel

theorem filtration_induction_over_list (F : tree_node_tree_pullback_submodule dep → add_monoid_algebra_abbrev Z)
    (hF : ∀ β S, β ∉ S → (∀ γ ∈ S, γ.1.2 ≤ β.1.2) →
      weight_bound_idempotent_and_weight_bounds Z.G wt (complement_weight_sum_idempotent_and_weight_bounds wt S) (complement_weight_sum_idempotent_and_weight_bounds wt (insert β S)) (F β) 0)
    (l : List (tree_node_tree_pullback_submodule dep)) : ∀ S : Finset (tree_node_tree_pullback_submodule dep), l.Nodup → (∀ β ∈ l, β ∉ S) →
      l.Pairwise (fun a b => a.1.2 ≤ b.1.2) → (∀ γ ∈ S, ∀ β ∈ l, γ.1.2 ≤ β.1.2) →
      weight_bound_idempotent_and_weight_bounds Z.G wt (complement_weight_sum_idempotent_and_weight_bounds wt S) (complement_weight_sum_idempotent_and_weight_bounds wt (S ∪ l.toFinset)) (list_prod_x Z F l) 0 := by
  induction l with
  | nil =>
    intro S _ _ _ _
    simpa [list_prod_x] using (weight_le_of_pointwise_le fun _ => le_rfl :
      weight_bound_idempotent_and_weight_bounds Z.G wt (complement_weight_sum_idempotent_and_weight_bounds wt S) (complement_weight_sum_idempotent_and_weight_bounds wt S) 1 0)
  | cons β l ih =>
    intro S hnd hS map_prod_eq_finprod h_pos_zero_two
    rw [List.nodup_cons] at hnd
    rw [List.pairwise_cons] at map_prod_eq_finprod
    have hl := ih (insert β S) hnd.2 (fun γ hγ hmem => by
        rcases Finset.mem_insert.1 hmem with rfl | hmem
        exacts [hnd.1 hγ, hS γ (List.mem_cons_of_mem _ hγ) hmem]) map_prod_eq_finprod.2
      (fun γ hγ b hb => by
        rcases Finset.mem_insert.1 hγ with rfl | hγ
        exacts [map_prod_eq_finprod.1 b hb, h_pos_zero_two γ hγ b (List.mem_cons_of_mem _ hb)])
    have hβ := hF β S (hS β (by simp)) fun γ hγ => h_pos_zero_two γ hγ β (by simp)
    have e : insert β S ∪ l.toFinset = S ∪ (β :: l).toFinset := by ext; simp
    rw [e] at hl
    simpa [list_prod_x] using hl.mul hβ

theorem filtration_difference_over_list (F F₀ : tree_node_tree_pullback_submodule dep → add_monoid_algebra_abbrev Z) {w₁ : V}
    (hF : ∀ β S, β ∉ S → (∀ γ ∈ S, γ.1.2 ≤ β.1.2) →
      weight_bound_idempotent_and_weight_bounds Z.G wt (complement_weight_sum_idempotent_and_weight_bounds wt S) (complement_weight_sum_idempotent_and_weight_bounds wt (insert β S)) (F β) 0)
    (hF₀ : ∀ β S, β ∉ S → (∀ γ ∈ S, γ.1.2 ≤ β.1.2) →
      weight_bound_idempotent_and_weight_bounds Z.G wt (complement_weight_sum_idempotent_and_weight_bounds wt S) (complement_weight_sum_idempotent_and_weight_bounds wt (insert β S)) (F₀ β) 0)
    (hD : ∀ β S, β ∉ S → (∀ γ ∈ S, γ.1.2 ≤ β.1.2) →
      weight_bound_idempotent_and_weight_bounds Z.G wt (complement_weight_sum_idempotent_and_weight_bounds wt S) (complement_weight_sum_idempotent_and_weight_bounds wt (insert β S)) (F β - F₀ β) w₁)
    (l : List (tree_node_tree_pullback_submodule dep)) : ∀ S : Finset (tree_node_tree_pullback_submodule dep), l.Nodup → (∀ β ∈ l, β ∉ S) →
      l.Pairwise (fun a b => a.1.2 ≤ b.1.2) → (∀ γ ∈ S, ∀ β ∈ l, γ.1.2 ≤ β.1.2) →
      weight_bound_idempotent_and_weight_bounds Z.G wt (complement_weight_sum_idempotent_and_weight_bounds wt S) (complement_weight_sum_idempotent_and_weight_bounds wt (S ∪ l.toFinset))
        (list_prod_x Z F l - list_prod_x Z F₀ l) w₁ := by
  induction l with
  | nil => intro S _ _ _ _; simpa [list_prod_x] using weight_bound_zero
  | cons β l ih =>
    intro S hnd hS map_prod_eq_finprod h_pos_zero_two
    rw [List.nodup_cons] at hnd
    rw [List.pairwise_cons] at map_prod_eq_finprod
    have hmem : ∀ γ ∈ l, γ ∉ insert β S := fun γ hγ hmem => by
      rcases Finset.mem_insert.1 hmem with rfl | hmem
      exacts [hnd.1 hγ, hS γ (List.mem_cons_of_mem _ hγ) hmem]
    have tag_bound : ∀ γ ∈ insert β S, ∀ b ∈ l, γ.1.2 ≤ b.1.2 := fun γ hγ b hb => by
      rcases Finset.mem_insert.1 hγ with rfl | hγ
      exacts [map_prod_eq_finprod.1 b hb, h_pos_zero_two γ hγ b (List.mem_cons_of_mem _ hb)]
    have analytic_section_result := hS β (by simp)
    have h_second_coord_le : ∀ γ ∈ S, γ.1.2 ≤ β.1.2 := fun γ hγ => h_pos_zero_two γ hγ β (by simp)
    have e : insert β S ∪ l.toFinset = S ∪ (β :: l).toFinset := by ext; simp
    have h₁ := ih (insert β S) hnd.2 hmem map_prod_eq_finprod.2 tag_bound
    have h₂ := filtration_induction_over_list Z wt F₀ hF₀ l (insert β S) hnd.2 hmem map_prod_eq_finprod.2 tag_bound
    rw [e] at h₁ h₂
    have split : list_prod_x Z F (β :: l) - list_prod_x Z F₀ (β :: l) =
        (list_prod_x Z F l - list_prod_x Z F₀ l) * F β + list_prod_x Z F₀ l * (F β - F₀ β) := by
      simp only [list_prod_x]; noncomm_ring
    rw [split]
    exact ((h₁.mul (hF β S analytic_section_result h_second_coord_le)).mono (le_of_eq (zero_add _).symm)).add
      ((h₂.mul (hD β S analytic_section_result h_second_coord_le)).mono (le_of_eq (add_zero _).symm))

theorem filtration_full_univ
    (hwt : ∀ β, ∀ s ∈ (Z.r β).support, wt β ≤ Finsupp.weight wt s) :
    weight_bound_idempotent_and_weight_bounds Z.G wt (complement_weight_sum_idempotent_and_weight_bounds wt ∅) (complement_weight_sum_idempotent_and_weight_bounds wt Finset.univ) (dual_pairing_element Z h) 0 := by
  have := filtration_induction_over_list Z wt (weighted_expansion Z h)
    (fun β _ hβ hS => filtration_step_h_element Z h wt (hwt β) hβ hS) (fin_curry_equiv dep) ∅ sorted_list_nodup
    (by simp) sorted_list_pairwise_le (by simp)
  rwa [Finset.empty_union, sorted_list_toFinset_eq_univ] at this
end h_section_32

end short_element_data
end bounded_height_framework_2.power_of_two_bounds_2.idempotent_and_weight_bounds
