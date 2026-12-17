module
public import Proofs.linear_form_witt_constructions
public import Proofs.schmidt_subspace_vanishing
public import Proofs.weight_bound_finitely_supported
public import Proofs.zmod_lattice_rank

@[expose] public section

noncomputable section
namespace entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions
open MvPolynomial

set_option linter.unusedSectionVars false
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {m : ℕ} {N : ℝ}

theorem bound_graded_ideal_witt_constructions (m : ℕ) (l : Fin 7) : special_index_seq (m + 1) l ≤ m + 1 := by unfold special_index_seq; split_ifs <;> omega

theorem zmod_lift_invariance_graded_ideal_witt_constructions {z : module_map_teichmuller.triplet_structure (ZMod (p ^ (m + 1)))} {z' : module_map_teichmuller.triplet_structure ℤ} {ω : Fin 7 →
    ℝ} {θ : ℝ}
    (h : ∀ l, ω l ≠ 0 → z l = (z' l : ZMod (p ^ (m + 1)))) :
    comap_submodule_graded_ideal_witt_constructions (special_index_seq (m + 1)) K (zmod_to_lattice_vector p K z) ω θ = comap_submodule_graded_ideal_witt_constructions (special_index_seq (m + 1)) K (int_to_witt_vector p K z') ω θ := by
  have : NeZero (p ^ (m + 1)) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  refine weighted_ideal_truncation_eq fun l hl => truncate_congr_graded_ideal_witt_constructions ?_
  have e : ((z l).val : ℤ) ≡ z' l [ZMOD (p : ℤ) ^ (m + 1)] := by
    rw [h l hl, ZMod.val_intCast]
    exact_mod_cast Int.mod_modEq _ _
  exact e.of_dvd (pow_dvd_pow _ (bound_graded_ideal_witt_constructions m l))

variable (p K m N) in
def submodule_map_from_constructors : move_type (module_map_teichmuller.triplet_structure ℤ) → Submodule K (filtration_dual p (special_index_seq (m + 1)) K N)
  | .t z T θ => dual_annihilator_of_submodule p _ K N (comap_submodule_graded_ideal_witt_constructions _ K (int_to_witt_vector p K z) (coefficients_small_mod_p T) (θ * N))
  | .c ω γ => dual_annihilator_of_submodule p _ K N (weight_lt_submodule_graded_ideal_witt_constructions_2 p _ K (fun l => (ω l : ℝ)) (γ * N))

theorem lift_eval_compat (x : boolean_formula (move_type (module_map_teichmuller.triplet_structure ℤ))) :
    (up (ZMod (p ^ (m + 1))) x).eval (zmod_to_submodule p K (m + 1) N) = x.eval (submodule_map_from_constructors p K m N) := by
  rw [up, boolean_formula.map, boolean_formula.eval_bind_eval]
  congr 1
  funext a
  cases a with
  | t z T θ =>
    simp only [boolean_formula.eval.eq_1, move_type.map, zmod_to_submodule, submodule_map_from_constructors]
    exact congrArg (dual_annihilator_of_submodule p _ K N) (zmod_lift_invariance_graded_ideal_witt_constructions (K := K) fun _ _ => rfl)
  | c ω γ => rfl

theorem mem_discriminant_set_insert_iff {α : Type} {f : α → Submodule K (filtration_dual p (special_index_seq (m +
    1)) K N)} {x₀ : boolean_formula α} {L : List (boolean_formula α)}
    {Q : main_hypotheses_bundle_automorphic_transfer_framework_2 K (special_index_seq (m + 1))} : Q ∈ coannihilator_map_to_series p _ K N ((boolean_formula.supList x₀ L).eval f) ↔
      Q ∈ coannihilator_map_to_series p _ K N (x₀.eval f) ∧ ∀ x ∈ L, Q ∈ coannihilator_map_to_series p _ K N (x.eval f) := by
  induction L with
  | nil => simp [boolean_formula.supList]
  | cons x L ih =>
    rw [show boolean_formula.supList x₀ (x :: L) = x.sup (boolean_formula.supList x₀ L) from rfl, boolean_formula.eval.eq_2, annihilator_sup_eq_meet,
        Submodule.mem_inf, ih, List.forall_mem_cons]
    tauto

theorem index_zero_of_le {V : Type} [AddCommGroup V] [Module K V] {A B : Submodule K V} (h : A ≤
    B) : relative_rank_complement A B = 0 := by
  rw [relative_rank_complement, sup_eq_right.2 h, sub_self]

theorem weight_nonneg_graded_ideal_witt_constructions (T : Finset (Fin 7)) (l : Fin 7) : 0 ≤ coefficients_small_mod_p T l :=
    by unfold coefficients_small_mod_p; split_ifs <;> norm_num

theorem height_monotone_in_weights {y : triplet_structure p (Fin 7) K} {ω ω' : Fin 7 → ℝ} (h : ∀ l, ω l ≤ ω' l) {θ : ℝ} :
    comap_submodule_graded_ideal_witt_constructions (special_index_seq (m + 1)) K y ω θ ≤ comap_submodule_graded_ideal_witt_constructions (special_index_seq (m + 1)) K y ω' θ := by
  intro Q hQ
  rw [mem_weighted_ideal_iff_coeff_vanishing] at hQ ⊢
  exact fun I hI => hQ I ((valuation_ring_monotone_in_bound h I).trans hI)

theorem weight_monotone_in_set {T T' : Finset (Fin 7)} (h : T ⊆ T') (l : Fin 7) : coefficients_small_mod_p T l ≤ coefficients_small_mod_p T' l := by
  unfold coefficients_small_mod_p
  by_cases hl : l ∈ T
  · simp [hl, h hl]
  · simp only [hl, ↓reduceIte]; split_ifs <;> norm_num

theorem height_dep_on_T_coords {z z' : module_map_teichmuller.triplet_structure (ZMod (p ^ (m +
    1)))} {T : Finset (Fin 7)} {θ : ℝ} (h : ∀ l ∈ T, z l = z' l) :
    comap_submodule_graded_ideal_witt_constructions (special_index_seq (m + 1)) K (zmod_to_lattice_vector p K z) (coefficients_small_mod_p T) θ = comap_submodule_graded_ideal_witt_constructions (special_index_seq (m +
        1)) K (zmod_to_lattice_vector p K z') (coefficients_small_mod_p T) θ := by
  refine weighted_ideal_truncation_eq fun l hl => ?_
  have hT : l ∈ T := by_contra fun hn => hl (by simp [coefficients_small_mod_p, hn])
  simp only [zmod_to_lattice_vector, int_to_witt_vector, h l hT]

theorem weight_eq_explicit : (fun l => (natural_params_struct.default_weight_vector l : ℝ)) = coefficients_small_mod_p {4, 5, 6} := by
  funext l; fin_cases l <;> simp [natural_params_struct.default_weight_vector, coefficients_small_mod_p]

private theorem discriminant_antitone {A B : Submodule K (main_hypotheses_bundle_automorphic_transfer_framework_2 K (special_index_seq (m + 1)))} (h : A ≤ B) :
    dual_annihilator_of_submodule p _ K N B ≤ dual_annihilator_of_submodule p _ K N A :=
  Submodule.dualAnnihilator_anti (Submodule.comap_mono h)

theorem bound_t_monotone {z z' : module_map_teichmuller.triplet_structure (ZMod (p ^ (m +
    1)))} {T T' : Finset (Fin 7)} {θ : ℝ} (hT : T ⊆ T')
    (h : ∀ l ∈ T, z l = z' l) : zmod_to_submodule p K (m + 1) N (.t z T' θ) ≤ zmod_to_submodule p K (m + 1) N (.t z' T θ) := by
  refine discriminant_antitone ?_
  rw [← height_dep_on_T_coords h]
  exact height_monotone_in_weights (weight_monotone_in_set hT)

theorem bound_t_shifted {z z' : module_map_teichmuller.triplet_structure (ZMod (p ^ (m +
    1)))} {T T' : Finset (Fin 7)} {θ θ' : ℝ} (hT : T ⊆ T')
    (h : ∀ l ∈ T, (l : ℕ) < 4 → z l = z' l) :
    zmod_to_submodule p K (m + 1) N (.t z T' θ') ≤ zmod_to_submodule p K (m + 1) N (.t z' T (θ' + θ)) ⊔ zmod_to_submodule p K (m +
                      1) N (.c natural_params_struct.default_weight_vector θ) := by
  set S := T.filter fun l : Fin 7 => (l : ℕ) < 4
  have hS : ∀ l ∈ S, z' l = z l := fun l hl => ((Finset.mem_filter.1 hl).elim (h l)).symm
  have hw : ∀ l, coefficients_small_mod_p T l ≤ coefficients_small_mod_p S l + (natural_params_struct.default_weight_vector l : ℝ) := by
    intro l
    rw [congrFun weight_eq_explicit l]
    unfold coefficients_small_mod_p
    split_ifs with h1 h2 h3 <;> try norm_num
    exact h2 (Finset.mem_filter.2 ⟨h1, by fin_cases l <;> simp_all⟩)
  rw [annihilator_antitone]
  simp only [zmod_to_submodule, annihilator_sup_eq_meet, annihilator_of_image_eq_meet]
  rintro Q ⟨⟨h1, hO⟩, h2, -⟩
  refine ⟨?_, hO⟩
  rw [add_mul] at h1
  have h3 := weighted_ideal_decompose_weight (fun l => NNReal.coe_nonneg _) hw h1 h2
  rw [height_dep_on_T_coords hS] at h3
  exact height_monotone_in_weights (weight_monotone_in_set ((Finset.filter_subset _ _).trans hT)) h3

theorem mem_box_of_bounds {d B : ℕ} {ω : Fin d → ℤ} (h : ∀ i, 0 ≤ ω i ∧ ω i ≤ B) : ω ∈ scaled_product_sum d B := by
  simp only [scaled_product_sum, List.mem_map, Finset.mem_toList, Finset.mem_univ, true_and]
  refine ⟨fun i => ⟨(ω i).toNat, by have := h i; omega⟩, funext fun i => ?_⟩
  simp [Int.toNat_of_nonneg (h i).1]

private theorem map_preserves_sig {A B : Type} [CommRing A] [CommRing B] (f : A →+*
    B) (v : Fin 3) (e : ℕ) (z : Fin 3 → A)
    (l : Fin 7) : f (sig v e z l) = sig v e (fun i => f (z i)) l := by
  fin_cases v <;> fin_cases l <;> simp [sig]

private theorem ring_hom_commutes_graded_ideal_witt_constructions {A B : Type} [CommRing A] [CommRing B] (f : A →+*
    B) (v : Fin 3) (z : Fin 2 → A)
    (l : Fin 7) : f (element_construction_module_map_teichmuller v z l) = element_construction_module_map_teichmuller v (fun i => f (z i)) l := by
  fin_cases v <;> fin_cases l <;> simp [element_construction_module_map_teichmuller]

theorem eval_sig_eq_sig (v : Fin 3) (e : ℕ) (ω : Fin 3 → ℤ) :
    (fun l => eval ω (sig v e (X : Fin 3 → MvPolynomial (Fin 3) ℤ) l)) = sig v e ω := by
  funext l
  rw [map_preserves_sig (eval ω)]
  simp

theorem eval_eq_graded_ideal_witt_constructions (v : Fin 3) (ω : Fin 2 → ℤ) :
    (fun l => eval ω (element_construction_module_map_teichmuller v (X : Fin 2 → MvPolynomial (Fin 2) ℤ) l)) = element_construction_module_map_teichmuller v ω := by
  funext l
  rw [ring_hom_commutes_graded_ideal_witt_constructions (eval ω)]
  simp

theorem sig_total_degree_bound (v : Fin 3) (e : ℕ) (l : Fin 7) :
    (sig v e (X : Fin 3 → MvPolynomial (Fin 3) ℤ) l).totalDegree ≤ e + 1 := by
  have hm : ((X 1 : MvPolynomial (Fin 3) ℤ) ^ e * X 2).totalDegree ≤ e + 1 :=
    (totalDegree_mul _ _).trans (add_le_add ((totalDegree_pow _ _).trans (by simp)) (by simp))
  have hs : ((X 1 : MvPolynomial (Fin 3) ℤ) ^ e * X 2 - X 0).totalDegree ≤ e + 1 :=
    (totalDegree_sub _ _).trans (max_le hm (by simp))
  fin_cases v <;> fin_cases l <;> simp [sig] <;> first | exact hm | exact hs

theorem total_degree_bound_graded_ideal_witt_constructions (v : Fin 3) (l : Fin 7) : (element_construction_module_map_teichmuller v (X : Fin 2 →
    MvPolynomial (Fin 2) ℤ) l).totalDegree ≤ 1 := by
  fin_cases v <;> fin_cases l <;> simp [element_construction_module_map_teichmuller]
  exact (totalDegree_add _ _).trans (max_le (by simp) (by simp))

theorem sig_eval_commutes {A : Type} [CommRing A] (v : Fin 3) (e : ℕ) (z : Fin 3 → ℤ) (l : Fin 7) :
    sig v e (fun i => (z i : A)) l = (sig v e z l : ℤ) := by
  simpa using (map_preserves_sig (Int.castRingHom A) v e z l).symm

theorem eval_commutes_graded_ideal_witt_constructions {A : Type} [CommRing A] (v : Fin 3) (z : Fin 2 → ℤ) (l : Fin 7) :
    element_construction_module_map_teichmuller v (fun i => (z i : A)) l = (element_construction_module_map_teichmuller v z l : ℤ) := by
  simpa using (ring_hom_commutes_graded_ideal_witt_constructions (Int.castRingHom A) v z l).symm

theorem monotone_in_degree_graded_ideal_witt_constructions : forall_D_t_T_o_m_x_R p (special_index_seq (m + 1)) K N ≤ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 N :=
  fun _ hQ => mem_closed_sublevel_iff.2 fun a ha => (mem_open_sublevel_iff.1 hQ a ha).le

theorem linear_decomposition (a b : ℝ) (x : spanning_communicator_condition (const_fin_fun 2 (m + 1))) :
    degree_2 p ![a, b] x = a * degree_2 p (coefficients_small_mod_p {0}) x + b * degree_2 p (coefficients_small_mod_p {1}) x := by
  simp only [degree_2, Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  obtain ⟨⟨l, j⟩, hj⟩ := v
  fin_cases l <;> simp [coefficients_small_mod_p] <;> ring

theorem zero_coefficients_graded_ideal_witt_constructions : int_to_witt_vector p K (0 : Fin 7 → ℤ) = 0 := by
  funext l
  simp [int_to_witt_vector]

end entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions
