import Proofs.witt_vector_decomposition_2
import Proofs.eigenvalue_fixed_points

section

open scoped BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle.main_theorems_and_valuation_conditions
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller bounded_height_framework.algebraic_number_theory_minkowski
open entropy_decomposition_determinant.probabilistic_independence_bounds (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 finsupp_zmod_p_pow transfer_structure_congruence single_finsupp_probabilistic_independence_bounds)
open Matrix

namespace weight_map_witt_vector_extension

variable {p : ℕ} [Fact p.Prime]

def lift_to_QD {B : Type} [Fintype B] (ν : B → ℕ) (x : B → witt_vector_over_Zp p) : witt_vector_finsupp p :=
  Finsupp.mapDomain ν (Finsupp.equivFunOnFinite.symm x)

def good_matrix_predicate {B : Type} [Fintype B] (ν : B → ℕ) (C : Set (witt_vector_finsupp p))
    (M : Matrix B B (witt_vector_over_Zp p)) : Prop :=
  ∀ x : B → witt_vector_over_Zp p, lift_to_QD ν x ∈ C → lift_to_QD ν (M *ᵥ x) ∈ C

variable {B : Type} [Fintype B] {ν : B → ℕ}

theorem extend_by_injection_apply (hν : ν.Injective) (x : B → witt_vector_over_Zp p) (b : B) : lift_to_QD ν x (ν b) = x b := by
  rw [lift_to_QD, Finsupp.mapDomain_apply' Set.univ _ (Set.subset_univ _) hν.injOn (Set.mem_univ b)]
  simp

theorem extend_zero_outside_range (x : B → witt_vector_over_Zp p) {l : ℕ} (hl : l ∉ Set.range ν) : lift_to_QD ν x l = 0 :=
  Finsupp.mapDomain_of_notMem_range _ _ hl

theorem extend_zero_pointwise (x : B → witt_vector_over_Zp p) {l : ℕ} (hl : ∀ b, ν b ≠ l) : lift_to_QD ν x l = 0 :=
  extend_zero_outside_range x (by rintro ⟨b, rfl⟩; exact hl b rfl)

theorem extend_unique_x (hν : ν.Injective) {w : witt_vector_finsupp p} {x : B → witt_vector_over_Zp p} (h : ∀ b, w (ν b) = x b)
    (h' : ∀ l ∉ Set.range ν, w l = 0) : w = lift_to_QD ν x := by
  ext l
  by_cases hl : l ∈ Set.range ν
  · obtain ⟨b, rfl⟩ := hl
    rw [h, extend_by_injection_apply hν]
  · rw [h' l hl, extend_zero_outside_range x hl]

theorem ghost_component_eq_val {m : ℕ} (a : finsupp_zmod_p_pow p m) (l : ℕ) : witt_vector_of_poly a l = ((a l).val : witt_vector_over_Zp p) := by
  simp [witt_vector_of_poly]

theorem single_witt_vector_to_zmod {m : ℕ} (l : ℕ) (c : ZMod (p ^ (m + 1))) :
    witt_vector_of_poly (Finsupp.single l c) = Finsupp.single l (c.val : witt_vector_over_Zp p) := by
  ext k
  rw [ghost_component_eq_val]
  by_cases h : l = k <;> simp [h]

theorem basis_element_maps_to_single {m : ℕ} (l : ℕ) : witt_vector_of_poly (single_finsupp_probabilistic_independence_bounds l : finsupp_zmod_p_pow p m) = Finsupp.single l 1 := by
  have : Fact (1 < p ^ (m + 1)) := ⟨Nat.one_lt_pow (Nat.succ_ne_zero m) (Fact.out : p.Prime).one_lt⟩
  rw [single_witt_vector_to_zmod, ZMod.val_one, Nat.cast_one]

theorem frobenius_action_on_finsupp {m : ℕ} (j : ℕ) (u : finsupp_zmod_p_pow p m) (w : witt_vector_finsupp p) :
    apply_g_to_sum (elementary_row_equiv j u) w = w + w j • witt_vector_of_poly (u.erase j) := by
  have : Fact (1 < p ^ (m + 1)) := ⟨Nat.one_lt_pow (Nat.succ_ne_zero m) (Fact.out : p.Prime).one_lt⟩
  have key : ∀ l, witt_vector_of_poly ((elementary_row_equiv j u).1 (single_finsupp_probabilistic_independence_bounds l)) =
      Finsupp.single l 1 + if l = j then witt_vector_of_poly (u.erase j) else 0 := by
    intro l
    rcases eq_or_ne l j with rfl | hl
    · simp only [shift_apply_at_index, ↓reduceIte]
      ext k
      rw [ghost_component_eq_val, Finsupp.add_apply, Finsupp.add_apply, ghost_component_eq_val]
      rcases eq_or_ne k l with rfl | hk
      · simp [ZMod.val_one]
      · simp [Ne.symm hk]
    · simp only [erase_id_at_single_other u hl, hl, ↓reduceIte, add_zero, basis_element_maps_to_single]
  unfold apply_g_to_sum
  simp_rw [key, smul_add, smul_ite, smul_zero, Finsupp.smul_single, smul_eq_mul, mul_one]
  rw [Finsupp.sum_add, Finsupp.sum_single, Finsupp.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [Finsupp.notMem_support_iff.1 h, zero_smul]

theorem zmod_sub_lift_divisibility {m : ℕ} (c : ℤ) :
    (p : witt_vector_over_Zp p) ^ (m + 1) ∣ (((c : ZMod (p ^ (m + 1))).val : ℕ) : witt_vector_over_Zp p) - (c : witt_vector_over_Zp p) := by
  have : NeZero (p ^ (m + 1)) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  have h : ((p ^ (m + 1) : ℕ) : ℤ) ∣ ((c : ZMod (p ^ (m + 1))).val : ℤ) - c := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [ZMod.natCast_zmod_val, sub_self]
  simpa using (Int.castRingHom (witt_vector_over_Zp p)).map_dvd h

omit [Fact p.Prime] in
theorem fixes_hyp {m j f : ℕ} {u : finsupp_zmod_p_pow p m} (hu : u f = 0) : map_scalar_mult (elementary_row_equiv j u) (hyp 1 f) = hyp 1 f :=
  image_eq_iff_preimage_eq fun v => by
    rw [hyperbolic_fixed_point, hyperbolic_fixed_point, elementary_row_equiv_apply, Finsupp.add_apply, Finsupp.smul_apply, Finsupp.erase_apply]
    split_ifs <;> simp [hu]

theorem transvection_matvec_apply [DecidableEq B] (a b : B) (c : witt_vector_over_Zp p) (x : B → witt_vector_over_Zp p) (k : B) :
    (transvection a b c *ᵥ x) k = x k + if k = a then c * x b else 0 := by
  rw [transvection, add_mulVec, one_mulVec, Pi.add_apply, single_mulVec, Function.update_apply,
      Pi.zero_apply]

variable {m : ℕ} {F : Finset ℕ} {C : Set (witt_vector_finsupp p)}

theorem matrix_congruence_preserves_membership (hν : ν.Injective) (hF : ∀ f ∈ F, ∀ b, ν b ≠ f)
    (hcong : ∀ v v' : witt_vector_finsupp p, v ∈ C → (∀ f ∈ F, v f = 0) → (∀ f ∈ F, v' f = 0) →
        v.sub_module_monotone_structure (m + 1) v' → v' ∈ C)
    {g h : Matrix B B (witt_vector_over_Zp p)} (hgh : ∀ a b, (p : witt_vector_over_Zp p) ^ (m + 1) ∣ g a b - h a b)
    (hg : good_matrix_predicate ν C g) :
    good_matrix_predicate ν C h := by
  intro x hx
  refine hcong _ _ (hg x hx) (fun f hf => extend_zero_pointwise _ (hF f hf))
    (fun f hf => extend_zero_pointwise _ (hF f hf)) fun l => ?_
  by_cases hl : l ∈ Set.range ν
  · obtain ⟨k, rfl⟩ := hl
    rw [extend_by_injection_apply hν, extend_by_injection_apply hν]
    simp only [mulVec, dotProduct, ← Finset.sum_sub_distrib, ← sub_mul]
    exact Finset.dvd_sum fun c _ => (hgh k c).mul_right _
  · rw [extend_zero_outside_range _ hl, extend_zero_outside_range _ hl, sub_zero]
    exact dvd_zero _

theorem transvection_satisfies_property [DecidableEq B] (hν : ν.Injective) (hF : ∀ f ∈ F, ∀ b, ν b ≠ f)
    (hcong : ∀ v v' : witt_vector_finsupp p, v ∈ C → (∀ f ∈ F, v f = 0) → (∀ f ∈ F, v' f = 0) →
        v.sub_module_monotone_structure (m + 1) v' → v' ∈ C)
    (homogeneous_component_preserved_under_move : ∀ (g : transfer_structure_congruence p m) (v : witt_vector_finsupp p), v ∈ C → (∀ f ∈ F, v f = 0) →
      (∀ f ∈ F, g.1 (single_finsupp_probabilistic_independence_bounds f) = single_finsupp_probabilistic_independence_bounds f ∧ map_scalar_mult g (hyp 1 f) = hyp 1 f) → apply_g_to_sum g v ∈ C)
    {a b : B} (hab : a ≠ b) (c : ℤ) : good_matrix_predicate ν C (transvection a b (c : witt_vector_over_Zp p)) := by
  intro x hx
  have kernel_nonzero : ν a ≠ ν b := hν.ne hab
  have h_homogeneous_in_set : ∀ f ∈ F, lift_to_QD ν x f = 0 := fun f hf => extend_zero_pointwise _ (hF f hf)
  have hm := homogeneous_component_preserved_under_move (elementary_row_equiv (ν b) (Finsupp.single (ν a) (c : ZMod (p ^ (m + 1))))) _ hx h_homogeneous_in_set fun f hf =>
    ⟨erase_id_at_single_other _ (hF f hf b).symm, fixes_hyp (Finsupp.single_eq_of_ne (hF f hf a).symm)⟩
  rw [frobenius_action_on_finsupp, Finsupp.erase_single_ne kernel_nonzero.symm, single_witt_vector_to_zmod, extend_by_injection_apply hν] at hm
  refine hcong _ _ hm (fun f hf => ?_) (fun f hf => extend_zero_pointwise _ (hF f hf))
      fun l => ?_
  · simp [h_homogeneous_in_set f hf, Finsupp.single_eq_of_ne (hF f hf a).symm]
  · by_cases hl : l ∈ Set.range ν
    · obtain ⟨k, rfl⟩ := hl
      rw [extend_by_injection_apply hν, transvection_matvec_apply, Finsupp.add_apply, extend_by_injection_apply hν,
          Finsupp.smul_apply]
      by_cases hk : k = a
      · subst hk
        rw [Finsupp.single_eq_same]
        simp only [↓reduceIte]
        rw [smul_eq_mul, add_sub_add_left_eq_sub, mul_comm (c : witt_vector_over_Zp p),
          ← mul_sub]
        exact (zmod_sub_lift_divisibility c).mul_left _
      · simp [Finsupp.single_eq_of_ne (hν.ne hk), hk]
    · have hla : l ≠ ν a := fun h => hl ⟨a, h.symm⟩
      rw [Finsupp.add_apply, extend_zero_outside_range _ hl, extend_zero_outside_range _ hl,
          Finsupp.smul_apply,
        Finsupp.single_eq_of_ne hla]
      simp

theorem diagonal_satisfies_property [DecidableEq B] (hν : ν.Injective) (hF : ∀ f ∈ F, ∀ b, ν b ≠ f)
    (homogeneous_scaling_identity : ∀ (a : ℕ) (t : (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)ˣ) (v : witt_vector_finsupp p), v ∈ C → (∀ f ∈ F, v f = 0) → a ∉ F →
      v.update a (WittVector.teichmuller p (t : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) * v a) ∈ C) (a : B) (t : (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)ˣ) :
    good_matrix_predicate ν C (diagonal (Function.update 1 a (WittVector.teichmuller p (t : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)))) := by
  intro x hx
  have hs := homogeneous_scaling_identity (ν a) t _ hx (fun f hf => extend_zero_pointwise _ (hF f hf)) fun h =>
      hF _ h a rfl
  convert hs using 1
  symm
  refine extend_unique_x hν (fun k => ?_) fun l hl => ?_
  · rw [Finsupp.update_apply, mulVec_diagonal, extend_by_injection_apply hν, extend_by_injection_apply hν]
    by_cases hk : k = a
    · subst hk
      simp
    · simp [hν.ne hk, Function.update_of_ne hk]
  · have hla : l ≠ ν a := by rintro rfl; exact hl ⟨a, rfl⟩
    simp [Finsupp.update_apply, hla, extend_zero_outside_range _ hl]

end weight_map_witt_vector_extension

open weight_map_witt_vector_extension in
theorem closure_under_operations_main_theorem : weight_map_witt_vector_extension := by
  intro h_bound_29 h_total_deg_zero p _ m F C hint hcong homogeneous_component_preserved_under_move homogeneous_scaling_identity v boolean_component_weight h_boolean_weight
  classical
  obtain ⟨e, he⟩ := Infinite.exists_notMem_finset (F ∪ v.support)
  have heF : e ∉ F := fun h => he (Finset.mem_union_left _ h)
  have homogeneous_form_eval_diophantine_approximation_main_2 : v e = 0 := Finsupp.notMem_support_iff.1 fun h => he (Finset.mem_union_right _ h)
  let ν : Option v.support → ℕ := fun o => o.elim e Subtype.val
  have hν : ν.Injective := by
    rintro (_ | ⟨a, ha⟩) (_ | ⟨b, hb⟩) h
    · rfl
    · exact (Finsupp.mem_support_iff.1 hb ((show b = e from h.symm) ▸ homogeneous_form_eval_diophantine_approximation_main_2)).elim
    · exact (Finsupp.mem_support_iff.1 ha ((show a = e from h) ▸ homogeneous_form_eval_diophantine_approximation_main_2)).elim
    · exact congrArg some (Subtype.ext h)
  have hF : ∀ f ∈ F, ∀ b, ν b ≠ f := by
    rintro f hf (_ | ⟨a, ha⟩) rfl
    · exact heF hf
    · exact Finsupp.mem_support_iff.1 ha (h_boolean_weight _ hf)
  let w : Matrix Unit v.support (witt_vector_over_Zp p) := fun _ l => v l
  have hw : matrix_submodule_retraction w := by
    obtain ⟨relative_measure_of_cell_submodule, h_last_bound⟩ := boolean_component_weight
    rw [matrix_submodule_retraction, linearIndependent_unique_iff]
    intro h
    have h0 := congrFun h ⟨relative_measure_of_cell_submodule, Finsupp.mem_support_iff.2 h_last_bound.ne_zero⟩
    exact (h_last_bound.map WittVector.constantCoeff).ne_zero
        (by simpa [WittVector.constantCoeff_apply, w] using h0)
  obtain ⟨i, g, hg, height_bound_bilinear⟩ := h_total_deg_zero p v.support Unit w hw
  have hQ := (h_bound_29 p (m + 1) (Option v.support) (good_matrix_predicate ν C)
    (fun a b c hab => transvection_satisfies_property hν hF hcong homogeneous_component_preserved_under_move hab c)
        (fun a t => diagonal_satisfies_property hν hF homogeneous_scaling_identity a t)
    (fun x hx => by rwa [one_mulVec]) (fun g h hg hh x
        hx => by rw [← mulVec_mulVec]; exact hg _ (hh x hx))
    (fun g h hgh hg => matrix_congruence_preserves_membership hν hF hcong hgh hg)).2 gᵀ (by rw [det_transpose, hg])
  set r : Option v.support := some (i ())
  have hbasis : lift_to_QD ν (Pi.single r 1) ∈ C := by
    have hmem := hint (single_finsupp_probabilistic_independence_bounds (ν r)) ⟨swap_indices p m 0 (ν r), by simp [probabilistic_independence_bounds.step_update, swap_indices_single]⟩
      fun f hf => Finsupp.single_eq_of_ne (hF f hf r).symm
    rw [basis_element_maps_to_single] at hmem
    convert hmem using 1
    symm
    refine extend_unique_x hν (fun k => ?_) fun l hl => ?_
    · by_cases hk : k = r
      · subst hk
        simp
      · rw [Finsupp.single_eq_of_ne (hν.ne hk), Pi.single_eq_of_ne hk]
    · exact Finsupp.single_eq_of_ne fun h => hl ⟨r, h.symm⟩
  convert hQ _ hbasis using 1
  rw [mulVec_single_one]
  refine extend_unique_x hν (fun k => ?_) fun l hl => ?_
  · rcases k with _ | l
    · simp [ν, homogeneous_form_eval_diophantine_approximation_main_2, r, (height_bound_bilinear ()).1]
    · simp [ν, r, (height_bound_bilinear ()).2, w]
  · by_contra h
    exact hl ⟨some ⟨l, Finsupp.mem_support_iff.2 h⟩, rfl⟩

end bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle.main_theorems_and_valuation_conditions

end

end

section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle.main_theorems_and_valuation_conditions
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space entropy_decomposition_determinant.module_map_teichmuller bounded_height_framework.algebraic_number_theory_minkowski
open entropy_decomposition_determinant.probabilistic_independence_bounds (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 finsupp_zmod_p_pow transfer_structure_congruence single_finsupp_probabilistic_independence_bounds alg_closure_zmod_p_probabilistic_independence_bounds dense_data_structure Core)

namespace teichmuller_cocycle_properties

variable {p m : ℕ} [Fact p.Prime]

open Classical in
def teichmuller_product_over_list {M : finite_strict_complete_distance.{0} (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)} (L : finsupp_zmod_p_pow p m → filtration_pair M) (D : ℕ) : finsupp_zmod_p_pow p m → List (finsupp_zmod_p_pow p m × algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) →
    (weighted_family M)ˣ
  | _, [] => 1
  | v, l :: u => if h : l.2 = 0 then teichmuller_product_over_list L D v u else
      ((L v).tor p D (Units.mk0 _ h))⁻¹ * (L (v + l.1)).tor p D (Units.mk0 _ h) * teichmuller_product_over_list L D
          (v + l.1) u

variable {Ω : finite_strict_complete_distance.{0} (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)} {κ : ℝ} (X : equivariant_zeta_structure m Ω κ)

theorem eq_teichmuller_cocycle_shift_naturality (D : ℕ) (v : finsupp_zmod_p_pow p m) (u : List (finsupp_zmod_p_pow p m × algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) : X.teichmuller_product D v u =
    teichmuller_product_over_list X.pair_lift_map D v u := by
  induction u generalizing v with
  | nil => rfl
  | cons l u ih => simp only [equivariant_zeta_structure.teichmuller_product, teichmuller_product_over_list, ih]

theorem torus_product_commutes_with_module_map {M M' : finite_strict_complete_distance.{0} (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)} {Φ : M.tomatroid_structure_entropy_decomposition_determinant_2.Hom M'.tomatroid_structure_entropy_decomposition_determinant_2} (hΦ : finite_strict_complete_distance.preserves_length Φ)
    (L : finsupp_zmod_p_pow p m → filtration_pair M)
    (D : ℕ) (v : finsupp_zmod_p_pow p m) (u : List (finsupp_zmod_p_pow p m × algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) :
    Units.map (hom_induces_alg_endo_subalgebra_map Φ).toMonoidHom (teichmuller_product_over_list L D v u) = teichmuller_product_over_list (fun w => filtration_pair.map hΦ (L w)) D v u := by
  induction u generalizing v with
  | nil => exact map_one _
  | cons l u ih =>
    simp only [teichmuller_product_over_list]
    split_ifs
    · exact ih v
    · rw [map_mul, map_mul, map_inv, filtration_pair.torus_map_commutes_with_homomorphism, filtration_pair.torus_map_commutes_with_homomorphism, ih]

theorem torus_product_equivariant_under_additive_map {M : finite_strict_complete_distance.{0} (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)} (L L' : finsupp_zmod_p_pow p m → filtration_pair M) (g : transfer_structure_congruence p m)
    (P : AddSubmonoid (finsupp_zmod_p_pow p m))
    (hL : ∀ w ∈ P, L w = L' (g.1 w)) (D : ℕ) (u : List (finsupp_zmod_p_pow p m × algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) (hu : ∀ l ∈ u, l.1 ∈ P) :
    ∀ v ∈ P, teichmuller_product_over_list L D v u = teichmuller_product_over_list L' D (g.1 v) (u.map fun l => (g.1 l.1, l.2)) := by
  induction u with
  | nil => intro v _; rfl
  | cons l u ih =>
    intro v boolean_component_weight
    have ih := ih fun l hl => hu l (List.mem_cons_of_mem _ hl)
    have hl := add_mem boolean_component_weight (hu l List.mem_cons_self)
    simp only [List.map_cons, teichmuller_product_over_list]
    split_ifs
    · exact ih v boolean_component_weight
    · rw [hL v boolean_component_weight, hL _ hl, ih _ hl, map_add]

theorem sum_commutes_with_additive_map (g : transfer_structure_congruence p m) (u : List (finsupp_zmod_p_pow p m × algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) : step_integral (u.map fun l => (g.1 l.1, l.2)) =
    g.1 (step_integral u) := by
  rw [step_integral, step_integral, map_list_sum, List.map_map, List.map_map]
  refine congrArg _ (List.map_congr_left fun l _ => ?_)
  by_cases h : l.2 = 0 <;> simp [h]

theorem sum_mem_of_all_mem {P : AddSubmonoid (finsupp_zmod_p_pow p m)} {u : List (finsupp_zmod_p_pow p m × algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)} (h : ∀ l ∈ u, l.1 ∈ P) :
    step_integral u ∈ P := by
  refine list_sum_mem fun x hx => ?_
  obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hx
  split_ifs
  exacts [zero_mem _, h l hl]

theorem from_zero (D : ℕ) (u : List (finsupp_zmod_p_pow p m × algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) : X.power_2 D u =
    units_to_order_iso (X.teichmuller_product D 0 u) • (X.pair_lift_map (step_integral u)).up := by
  have h := X.main_teichmuller_lift_formula D 0 u
  rwa [Z_update_trivial, map_one, one_smul, zero_add] at h

theorem naturality_teichmuller_cocycle_shift_naturality {M : finite_strict_complete_distance.{0} (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)} {Φ : Ω.tomatroid_structure_entropy_decomposition_determinant_2.Hom M.tomatroid_structure_entropy_decomposition_determinant_2} (hΦ : finite_strict_complete_distance.preserves_length Φ) (D : ℕ)
    (u : List (finsupp_zmod_p_pow p m × algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) :
    map_field_element hΦ (X.power_2 D u) = units_to_order_iso (teichmuller_product_over_list (fun w => filtration_pair.map hΦ (X.pair_lift_map w)) D 0 u) •
        (filtration_pair.map hΦ (X.pair_lift_map (step_integral u))).up := by
  rw [from_zero, map_field_element_smul_units, eq_teichmuller_cocycle_shift_naturality, torus_product_commutes_with_module_map]
  rfl

theorem equivariant_map_commutes_with_action {M : finite_strict_complete_distance.{0} (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)} {Φ : Ω.tomatroid_structure_entropy_decomposition_determinant_2.Hom M.tomatroid_structure_entropy_decomposition_determinant_2} (hΦ : finite_strict_complete_distance.preserves_length Φ) (g : transfer_structure_congruence p m)
    (x : Ω.F) :
    map_field_element hΦ (X.a g • x) = map_field_element ((X.act.hom_is_group_hom g).comp hΦ) x :=
  step_function_structure_entropy_decomposition_determinant.ext (funext fun _ => rfl)

theorem hom_comp_evaluation {M M' M'' : finite_strict_complete_distance.{0} (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)} {Φ : M.tomatroid_structure_entropy_decomposition_determinant_2.Hom M'.tomatroid_structure_entropy_decomposition_determinant_2} {Ψ : M'.tomatroid_structure_entropy_decomposition_determinant_2.Hom M''.tomatroid_structure_entropy_decomposition_determinant_2}
    (hΦ : finite_strict_complete_distance.preserves_length Φ) (hΨ : finite_strict_complete_distance.preserves_length Ψ) (x : M.F) : map_field_element (hΦ.comp hΨ) x =
        map_field_element hΨ (map_field_element hΦ x) :=
  step_function_structure_entropy_decomposition_determinant.ext (funext fun _ => rfl)

omit [Fact p.Prime] in
theorem shift_fixes_vanishing_vector {s : transfer_structure_congruence p m} {i : ℕ} (hs : permutation_action_condition s i) {w : finsupp_zmod_p_pow p m} (h0 : w 0 = 0) (hi : w i = 0) :
    s.1 w = w := by
  conv_lhs => rw [← Finsupp.sum_single w]
  conv_rhs => rw [← Finsupp.sum_single w]
  simp only [Finsupp.sum, map_sum]
  refine Finset.sum_congr rfl fun l hl => ?_
  have hw := Finsupp.mem_support_iff.1 hl
  have h_last_bound : l ≠ 0 := by rintro rfl; exact hw h0
  have hli : l ≠ i := by rintro rfl; exact hw hi
  have e := hs l
  rw [Equiv.swap_apply_of_ne_of_ne h_last_bound hli] at e
  rw [← Finsupp.smul_single_one, map_smul]
  exact congrArg _ e

theorem shift_maps_unit_vector {s : transfer_structure_congruence p m} {i : ℕ} (hs : permutation_action_condition s i) : map_scalar_mult s (hyp 1 0) = hyp 1 i := by
  rw [map_of_hyp_submodule, mul_one, hyp, hyp]
  congr 1
  ext v
  constructor
  · rintro ⟨l, hl, rfl⟩
    refine ⟨Equiv.swap 0 i l, fun e => hl ?_, (hs l).symm⟩
    exact (Equiv.swap_apply_eq_iff.1 e).trans (Equiv.swap_apply_right 0 i)
  · rintro ⟨l, hl, rfl⟩
    refine ⟨Equiv.swap 0 i l, fun e => hl ?_, ?_⟩
    · exact (Equiv.swap_apply_eq_iff.1 e).trans (Equiv.swap_apply_left 0 i)
    · change s.1 (single_finsupp_probabilistic_independence_bounds _) = single_finsupp_probabilistic_independence_bounds l
      rw [hs, Equiv.swap_apply_self]

theorem zeta_and_torus_under_action {M : finite_strict_complete_distance.{0} (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)} {φ : Ω.tomatroid_structure_entropy_decomposition_determinant_2.Hom M.tomatroid_structure_entropy_decomposition_determinant_2} (hφ : finite_strict_complete_distance.preserves_length φ)
    (z : cost_structure p m → M.F)
    (hz : ∀ N, fg_or_eventually N → map_field_element hφ (X.ζ N) = z N) {s : transfer_structure_congruence p m} {i : ℕ} (hs : permutation_action_condition s i) {w : finsupp_zmod_p_pow p m}
    (h0 : w 0 = 0) (hi : w i = 0) :
    map_field_element ((X.act.hom_is_group_hom s).comp hφ) (X.pair_lift_map w).up = z (to_subspace_family (single_finsupp_probabilistic_independence_bounds i + w)) ∧
      map_field_element ((X.act.hom_is_group_hom s).comp hφ) (X.pair_lift_map w).eval_composed_with_w_nonzero = z (hyp 1 i) := by
  constructor
  · change map_field_element _ (X.ζ (to_subspace_family (single_finsupp_probabilistic_independence_bounds 0 + w.erase 0))) = _
    rw [← equivariant_map_commutes_with_action, X.action_on_zeta_equiv s (.inl (Submodule.fg_span_singleton _)), map_preserves_span_module_map_teichmuller, Set.image_singleton,
        map_add,
      Finsupp.erase_of_notMem_support (by simpa using h0), shift_fixes_vanishing_vector hs h0 hi, hs,
          Equiv.swap_apply_left]
    exact hz _ (.inl (Submodule.fg_span_singleton _))
  · change map_field_element _ (X.ζ (hyp 1 0)) = _
    rw [← equivariant_map_commutes_with_action, X.action_on_zeta_equiv s (.inr (co_ideal_hyperplane_decomposition.hyperplane_eventually_in_submodule 0)), shift_maps_unit_vector hs]
    exact hz _ (.inr (co_ideal_hyperplane_decomposition.hyperplane_eventually_in_submodule i))

omit [Fact p.Prime] in
theorem embed_additivity (ι : ℕ ↪ ℕ) (a b : finsupp_zmod_p_pow p m) : teichmuller_rep_eval ι (a + b) = teichmuller_rep_eval ι a + teichmuller_rep_eval ι b := by
  funext ω
  simp [teichmuller_rep_eval, probabilistic_independence_bounds.submodule_x, Finsupp.sum_add_index', add_mul]

def vanishing_submonoid (h : exists_renaming_subgroup) (g : transfer_structure_congruence p m) (ι : ℕ ↪ ℕ) (i : ℕ) : AddSubmonoid (finsupp_zmod_p_pow p m) where
  carrier := {w | w 0 = 0 ∧ w i = 0 ∧ g.1 w 0 = 0 ∧ g.1 w i = 0 ∧ loc_rename h (teichmuller_rep_eval ι w) = teichmuller_rep_eval ι (g.1 w)}
  add_mem' := by
    rintro a b ⟨a0, independent_x, independent_pair_cond, h_independent, ha⟩ ⟨index_three, bi, c_pow_ne_zero, h_bi, hb⟩
    refine ⟨by simp [a0, index_three], by simp [independent_x, bi], by simp [independent_pair_cond, c_pow_ne_zero], by simp [h_independent, h_bi], ?_⟩
    rw [map_add, embed_additivity, embed_additivity, ← ha, ← hb]
    rfl
  zero_mem' := by
    refine ⟨rfl, rfl, by simp, by simp, ?_⟩
    simp only [map_zero]
    funext ω
    simp [teichmuller_rep_eval, probabilistic_independence_bounds.submodule_x]

end teichmuller_cocycle_properties

open teichmuller_cocycle_properties in
theorem second_main_statement : teichmuller_cocycle_properties := by
  intro h_intro_var_20 w_hypothesis p _ _ W _ D S U lam m hU hUI intro_hypothesis ι Ω κ X φ hφ h_special_eigenvector h g s i E u hs kernel_preservation_bounded_height_polynomials_and_eigenform_exi hu explicit_5x5_matrix hfix
  let K := (X.act.hom_is_group_hom s).comp hφ
  have hu' : ∀ l ∈ u, l.1 ∈ vanishing_submonoid h g ι i := hu
  have hL : ∀ w ∈ vanishing_submonoid h g ι i, filtration_pair.map (K.comp (W.log_bound_invariant h)) (X.pair_lift_map w) =
      filtration_pair.map K (X.pair_lift_map (g.1 w)) := by
    rintro w ⟨h0, hi, hg0, hgi, boolean_component_weight⟩
    obtain ⟨up, eval_composed_with_w_nonzero⟩ := zeta_and_torus_under_action X hφ _ h_special_eigenvector hs h0 hi
    obtain ⟨up', h_single_index⟩ := zeta_and_torus_under_action X hφ _ h_special_eigenvector hs hg0 hgi
    refine filtration_pair.ext ?_ ?_
    · change map_field_element (K.comp (W.log_bound_invariant h)) (X.pair_lift_map w).up = map_field_element K (X.pair_lift_map (g.1 w)).up
      rw [hom_comp_evaluation K (W.log_bound_invariant h), up, up']
      have e := w_hypothesis p W D S U lam m hU hUI intro_hypothesis ι h (single_finsupp_probabilistic_independence_bounds i + w) (single_finsupp_probabilistic_independence_bounds i + g.1 w) (m + 1)
        (unit_entry_implies_initial_value (l := i) (by simp [hi])) (unit_entry_implies_initial_value (l := i) (by simp [hgi])) le_rfl
        (by rw [embed_additivity, embed_additivity, ← boolean_component_weight]; exact congrArg (· + loc_rename h (teichmuller_rep_eval ι w)) explicit_5x5_matrix)
      rwa [succ_eq_span_singleton_module_map_teichmuller_2, succ_eq_span_singleton_module_map_teichmuller_2] at e
    · change map_field_element (K.comp (W.log_bound_invariant h)) (X.pair_lift_map w).eval_composed_with_w_nonzero = map_field_element K (X.pair_lift_map (g.1 w)).eval_composed_with_w_nonzero
      rw [hom_comp_evaluation K (W.log_bound_invariant h), eval_composed_with_w_nonzero, h_single_index]
      exact hfix _ (h_intro_var_20 p W D S U lam m ι i hU hUI intro_hypothesis).2
  rw [equivariant_map_commutes_with_action, equivariant_map_commutes_with_action, show h • map_field_element K (X.power_2 E u) = map_field_element (K.comp (W.log_bound_invariant h)) (X.power_2 E u) from
    step_function_structure_entropy_decomposition_determinant.ext (funext fun _ => rfl), naturality_teichmuller_cocycle_shift_naturality, naturality_teichmuller_cocycle_shift_naturality,
        torus_product_equivariant_under_additive_map _ (fun w => filtration_pair.map K (X.pair_lift_map w)) g _ hL E u hu' 0
    (zero_mem _), map_zero,
    sum_commutes_with_additive_map, hL _ (sum_mem_of_all_mem hu')]

end bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle.main_theorems_and_valuation_conditions

end

end
