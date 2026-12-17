import Proofs.roth_theorem_height_bound
import Proofs.size_tower_growth_bounds

noncomputable section
namespace bounded_height_framework.V.height_bound_roth_theorem
open MvPolynomial
open bounded_height_framework.height_bound_implications.algebraic_height_bounds_4 (MainHypothesis mv_polynomial_l1_norm_polynomial_l1_norm_height)
open bounded_height_framework.V.algebraic_independence_bounding (trivial_square_zero_spec jacobian_nondegeneracy_algebraic_independence_bounding)
open bounded_height_framework.V.height_bound_framework_2.recursive_height_bound_chain (subst)
open Fintype (card)

namespace polynomial_rename_combined_map

section section_main_3

theorem zero_matrix_exponentially_small {α : Type} {X b : ℕ} : MainHypothesis X b (0 : MvPolynomial α ℤ) :=
  ⟨by simp, by simp [mv_polynomial_l1_norm_polynomial_l1_norm_height]⟩

theorem rename_injective_height_transfer_and_size_bounds {α β : Type} {f : α → β} (hf : Function.Injective f) {X b : ℕ} {P : MvPolynomial α ℤ}
    (h : MainHypothesis X b P) : MainHypothesis X b (rename f P) := by
  classical
  have hn : mv_polynomial_l1_norm_polynomial_l1_norm_height (rename f P) = mv_polynomial_l1_norm_polynomial_l1_norm_height P := by
    unfold mv_polynomial_l1_norm_polynomial_l1_norm_height
    rw [support_rename_of_injective hf, Finset.sum_image fun _ _ _ _ h => Finsupp.mapDomain_injective hf h]
    simp [coeff_rename_mapDomain f hf]
  exact ⟨(totalDegree_rename_le f P).trans h.1, hn.trans_le h.2⟩

theorem subst_rename_sum_inr_eq_map {π ι F : Type} [CommRing F] (p : π → F) (Q : MvPolynomial ι ℤ) :
    subst p (rename Sum.inr Q) = map (algebraMap ℤ F) Q := by
  unfold subst
  rw [aeval_rename, Sum.elim_comp_inr]
  induction Q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X q k hq => simp only [map_mul, hq, aeval_X, map_X]

theorem pderiv_rename_injective_approximation_algebraic_properties {α β F : Type} [Fintype α] [Fintype β] [DecidableEq β] [CommRing F] {f : α → β}
    (hf : Function.Injective f) (u x : β → F) (P : MvPolynomial α ℤ) :
    ∑ l, u l * aeval x (pderiv l (rename f P)) = ∑ o, u (f o) * aeval (x ∘ f) (pderiv o P) := by
  symm
  refine Fintype.sum_of_injective f hf _ _ (fun l hl => ?_) (fun o => ?_)
  · rw [pderiv_eq_zero_of_notMem_vars, map_zero, mul_zero]
    intro hl'
    obtain ⟨o, -, rfl⟩ := Finset.mem_image.1 (vars_rename f P hl')
    exact hl ⟨o, rfl⟩
  · rw [pderiv_rename hf, aeval_rename]

theorem derivation_chain_rule_mvpolynomial_derivations_monotonicity_valuations {ι K : Type} [Fintype ι] [Field K] [CharZero K] (d : Derivation ℚ K K) (y : ι → K)
    (Q : MvPolynomial ι ℤ) : d (aeval y Q) = ∑ l, aeval y (pderiv l Q) * d (y l) := by
  classical
  induction Q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p i hp =>
    have hx : ∀ l, aeval y (pderiv l (p * X i)) = (if i = l then aeval y p else 0) + y i * aeval y (pderiv l p) := by
      intro l
      rw [Derivation.leibniz, pderiv_X, Pi.single_apply]
      split_ifs with h <;> simp [smul_eq_mul]
    simp only [hx, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    rw [map_mul, aeval_X, Derivation.leibniz, hp, smul_eq_mul, smul_eq_mul, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun l _ => by ring

end section_main_3

section System
variable {σ : Type} {s r : ℕ} (e : Fin s ↪ σ)

def local_deriv_bound (i : σ) (o : Option (Fin s)) : σ ⊕ Fin r := .inl (o.elim i e)

theorem none_eq_inl (i : σ) : local_deriv_bound (r := r) e i none = .inl i := rfl

theorem some_eq_inl_e (i : σ) (j : Fin s) : local_deriv_bound (r := r) e i (some j) = .inl (e j) := rfl

theorem injective_outside_range {i : σ} (hi : i ∉ Set.range e) : Function.Injective (local_deriv_bound (r := r) e i) := by
  rintro (_ | j) (_ | j') h <;> simp only [local_deriv_bound, Option.elim, Sum.inl.injEq] at h
  · rfl
  · exact absurd ⟨j', h.symm⟩ hi
  · exact absurd ⟨j, h⟩ hi
  · rw [e.injective h]

def image_of_e_as_finset : Finset (σ ⊕ Fin r) := Finset.univ.map (e.trans (Function.Embedding.inl))

theorem mem_image_iff_range {i : σ} : (.inl i : σ ⊕ Fin r) ∈ image_of_e_as_finset e ↔ i ∈ Set.range e := by
  simp [image_of_e_as_finset]

theorem inr_not_mem_image_of_e (k : Fin r) : (.inr k : σ ⊕ Fin r) ∉ image_of_e_as_finset e := by
  simp [image_of_e_as_finset]

def field_index_equiv : Fin s ≃ image_of_e_as_finset (r := r) e :=
  Equiv.ofBijective (fun i => ⟨.inl (e i), (mem_image_iff_range e).2 ⟨i, rfl⟩⟩)
    ⟨fun i i' h => e.injective (Sum.inl_injective (congrArg Subtype.val h)), fun ⟨l, hl⟩ => by
      obtain ⟨i, -, rfl⟩ := Finset.mem_map.1 hl
      exact ⟨i, rfl⟩⟩

open Classical in
def build_covering_data (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ) (P : σ → MvPolynomial (Option (Fin s)) ℤ) :
    σ ⊕ Fin r → MvPolynomial (σ ⊕ Fin r) ℤ :=
  Sum.elim (fun i => if i ∈ Set.range e then 0 else rename (local_deriv_bound e i) (P i)) ρ

theorem combined_map_inl_outside_range (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ) (P : σ → MvPolynomial (Option (Fin s)) ℤ) {i : σ}
    (hi : i ∉ Set.range e) : build_covering_data e ρ P (.inl i) = rename (local_deriv_bound e i) (P i) := by
  simp [build_covering_data, hi]

theorem combined_map_inr_eq_rho (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ) (P : σ → MvPolynomial (Option (Fin s)) ℤ) (k : Fin r) :
    build_covering_data e ρ P (.inr k) = ρ k := rfl

theorem combined_map_preserves_property {ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ} {P : σ → MvPolynomial (Option (Fin s)) ℤ} {X b : ℕ}
    (hρ : ∀ k, MainHypothesis X b (ρ k)) (hP : ∀ i ∉ Set.range e, MainHypothesis X b (P i)) (l : σ ⊕ Fin r) :
    MainHypothesis X b (build_covering_data e ρ P l) := by
  classical
  rcases l with i | k
  · by_cases hi : i ∈ Set.range e
    · simp only [build_covering_data, Sum.elim_inl, hi, if_true]
      exact zero_matrix_exponentially_small
    · rw [combined_map_inl_outside_range e ρ P hi]
      exact rename_injective_height_transfer_and_size_bounds (injective_outside_range e hi) (hP i hi)
  · exact hρ k

end System

section Tangent
variable {F σ : Type} [Field F] [Fintype σ] [DecidableEq σ] {s r : ℕ} {e : Fin s ↪ σ}
  {ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ} {P : σ → MvPolynomial (Option (Fin s)) ℤ} {x : σ ⊕ Fin r → F}
  {V : Matrix σ (σ ⊕ Fin r) F}

theorem jacobian_nonsingular_independence (hT : trivial_square_zero_spec ρ x V)
    (hP : ∀ i ∉ Set.range e, aeval (x ∘ local_deriv_bound e i) (pderiv none (P i)) ≠ 0) (u : σ ⊕ Fin r → F)
    (he : ∀ j, u (.inl (e j)) = 0)
    (hu : ∀ i ∉ Set.range e, ∑ o, u (local_deriv_bound e i o) * aeval (x ∘ local_deriv_bound e i) (pderiv o (P i)) = 0)
    (hρ : ∀ k, ∑ l, u l * aeval x (pderiv l (ρ k)) = 0) : u = 0 := by
  have hl : ∀ i, u (.inl i) = 0 := by
    intro i
    by_cases hi : i ∈ Set.range e
    · obtain ⟨j, rfl⟩ := hi
      exact he j
    · have h := hu i hi
      rw [Fintype.sum_option] at h
      simp only [none_eq_inl, some_eq_inl_e, he, zero_mul, Finset.sum_const_zero, add_zero] at h
      exact (mul_eq_zero.1 h).resolve_right (hP i hi)
  have hr : (fun k => u (.inr k)) = 0 := by
    have hM : (Matrix.of fun i j => aeval x (pderiv (.inr j) (ρ i))).det ≠ 0 := hT.2.1
    refine Matrix.eq_zero_of_mulVec_eq_zero hM (funext fun k => ?_)
    have h := hρ k
    rw [Fintype.sum_sum_type] at h
    simp only [hl, zero_mul, Finset.sum_const_zero, zero_add] at h
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply]
    rw [← h]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  funext l
  rcases l with l | l
  · exact hl l
  · exact congrFun hr l

theorem combined_map_satisfies (hT : trivial_square_zero_spec ρ x V)
    (hP : ∀ i ∉ Set.range e, aeval (x ∘ local_deriv_bound e i) (P i) = 0 ∧ aeval (x ∘ local_deriv_bound e i) (pderiv none (P i)) ≠ 0) :
    jacobian_nondegeneracy_algebraic_independence_bounding (image_of_e_as_finset e) (fun l => map (algebraMap ℤ F) (build_covering_data e ρ P l)) x := by
  refine ⟨?_, fun v cons_le_sum_pairs frame_derivative_formula => jacobian_nonsingular_independence hT (fun i hi => (hP i hi).2) v
    (fun j => cons_le_sum_pairs _ ((mem_image_iff_range e).2 ⟨j, rfl⟩)) (fun i hi => ?_) (fun k => ?_)⟩
  · rintro (i | k) hl
    · have hi : i ∉ Set.range e := fun h => hl ((mem_image_iff_range e).2 h)
      rw [aeval_map_algebraMap, combined_map_inl_outside_range e ρ P hi, aeval_rename]
      exact (hP i hi).1
    · rw [aeval_map_algebraMap, combined_map_inr_eq_rho]
      exact hT.1 k
  · have h := frame_derivative_formula (.inl i) fun h => hi ((mem_image_iff_range e).1 h)
    simp only [pderiv_map, aeval_map_algebraMap, combined_map_inl_outside_range e ρ P hi] at h
    rwa [pderiv_rename_injective_approximation_algebraic_properties (injective_outside_range e hi)] at h
  · have h := frame_derivative_formula (.inr k) (inr_not_mem_image_of_e e k)
    simpa only [pderiv_map, aeval_map_algebraMap, combined_map_inr_eq_rho] using h

theorem derivative_sum_vanishes_polynomial_rename_combined_map (hT : trivial_square_zero_spec ρ x V) (b : σ → F) (k : Fin r) :
    ∑ l, (∑ t, b t * V t l) * aeval x (pderiv l (ρ k)) = 0 := by
  simp only [Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, hT.2.2.2, mul_zero, Finset.sum_const_zero]

end Tangent

theorem germ_order_reduction {F : Type} [Field F] (𝒢 : Germ F) {a X L : ℕ} (h : 𝒢.valuation_compatibility_state_machine_expansion a X L 3) :
    𝒢.valuation_compatibility_state_machine_expansion a X (L + threshold_power a 1) 2 := by
  have h1 : threshold_power a 1 ≤ threshold_power a 2 := function_monotone_in_k a (by norm_num)
  have h2 : 2 * threshold_power a 2 ≤ threshold_power a 3 := binom_double_le_succ a 2
  refine ⟨h.1, h.2.1.trans (Nat.le_add_right _ _), h.2.2.1, fun H hH hs => h.2.2.2 H hH ?_⟩
  exact property_monotone_in_b (by have := h.2.2.1; omega) le_rfl (size_monotone_inductive_step_arithmetic (by omega)) hs

end polynomial_rename_combined_map

open polynomial_rename_combined_map in
theorem main_theorem_height_bound_roth_theorem_2 : polynomial_rename_combined_map := by
  intro hreg group_morphism_eq_of_hom_eq h_covering_5 F σ _ _ _ _ a X L r s e ρ P x V A hσ h_a_le_l hX hx hρ hT mem_v_all hA1 hP
  have hP' : ∀ i ∉ Set.range e, MainHypothesis X (size L) (P i) ∧ aeval (x ∘ local_deriv_bound e i) (P i) = 0 ∧
      aeval (x ∘ local_deriv_bound e i) (pderiv none (P i)) ≠ 0 ∧
      ∀ k, ∑ o, aeval (x ∘ local_deriv_bound e i) (pderiv o (P i)) * A k (local_deriv_bound e i o) = 0 := hP
  obtain ⟨h_full_equiv, hs₀, -⟩ := group_morphism_eq_of_hom_eq.2
  haveI : IsEmpty (Fin h_full_equiv.s) := by rw [hs₀]; infer_instance
  have hcard : card (σ ⊕ Fin r) ≤ a := by simpa [Fintype.card_sum] using hσ
  obtain ⟨𝒢, ε, ξ, e', hξ, -, hT', house_zero_eq_zero_house_function_and_theta_polynomials⟩ := h_covering_5 ℚ F h_full_equiv a X L Empty (σ ⊕ Fin r) Empty.elim (image_of_e_as_finset e)
    (fun l => rename Sum.inr (build_covering_data e ρ P l)) x (by omega) h_a_le_l hX
    (by simpa using leq_two_pow hcard) (fun k => k.elim)
    (fun l => rename_injective_height_transfer_and_size_bounds Sum.inr_injective (combined_map_preserves_property e hρ (fun i hi => (hP' i hi).1) l))
    (by
      simp only [subst_rename_sum_inr_eq_map]
      exact combined_map_satisfies hT fun i hi => ⟨(hP' i hi).2.1, (hP' i hi).2.2.1⟩)
  have element_in_b : ∀ i ∉ Set.range e, aeval (ξ ∘ local_deriv_bound e i) (P i) = 0 := fun i hi => by
    have h := house_zero_eq_zero_house_function_and_theta_polynomials (.inl i) fun h => hi ((mem_image_iff_range e).1 h)
    rwa [aeval_rename, Sum.elim_comp_inr, combined_map_inl_outside_range e ρ P hi, aeval_rename] at h
  have hzρ : ∀ k, aeval ξ (ρ k) = 0 := fun k => by
    have h := house_zero_eq_zero_house_function_and_theta_polynomials (.inr k) (inr_not_mem_image_of_e e k)
    rwa [aeval_rename, Sum.elim_comp_inr, combined_map_inr_eq_rho] at h
  let j : Fin s ≃ Fin 𝒢.s := (field_index_equiv e).trans ((Equiv.emptySum (Fin h_full_equiv.s) _).symm.trans e')
  have hj : ∀ i, 𝒢.T (j i) = ξ (.inl (e i)) := fun i => hT' (field_index_equiv e i)
  refine ⟨𝒢, j, ξ, ⟨hcard, fun l => ⟨(hξ l).1, by rw [(hξ l).2]; exact hx l⟩⟩, funext fun l => (hξ l).2,
    funext fun i => (hj i).symm, hzρ, fun h_val_compat_4 i => ?_⟩
  have hR := hreg F 𝒢 a X (L + threshold_power a 1)
  have h_ih_result_5 : ∀ l, 𝒢.D (j i) (ξ l) ∈ 𝒢.z.A := fun l =>
    (hR.2.2.2.2.2.1 (ξ l) (𝒢.D (j i)) (germ_order_reduction 𝒢 h_val_compat_4) (hξ l).1 fun i' => (hR.2.1 hX).1.2 (j i) i').1
  have hmem : ∀ l, ξ l ∈ 𝒢.z.A := fun l => (hξ l).1.1
  have hdiff : ∀ {ι : Type} [Fintype ι] (f : ι → σ ⊕ Fin r) (Q : MvPolynomial ι ℤ), aeval (ξ ∘ f) Q = 0 →
      ∑ o, 𝒢.z.val (𝒢.D (j i) (ξ (f o))) * aeval (x ∘ f) (pderiv o Q) = 0 := by
    intro ι _ f Q hQ
    have hy : ∀ o, (ξ ∘ f) o ∈ 𝒢.z.A := fun o => hmem (f o)
    have hxf : 𝒢.z.val ∘ (ξ ∘ f) = x ∘ f := funext fun o => (hξ (f o)).2
    have log_height_bound : ∀ o, aeval (ξ ∘ f) (pderiv o Q) * 𝒢.D (j i) ((ξ ∘ f) o) ∈ 𝒢.z.A := fun o =>
      𝒢.z.A.mul_mem (valuation_commutes_with_aeval_algebraic_independence_derivations_2 𝒢.z _ hy _).1 (h_ih_result_5 (f o))
    have h0 : 𝒢.z.val (𝒢.D (j i) (aeval (ξ ∘ f) Q)) = 0 := by rw [hQ, map_zero, valuation_zero_at_zero_valuation_residue_field_approximation]
    rw [derivation_chain_rule_mvpolynomial_derivations_monotonicity_valuations, (val_sum_on_A 𝒢.z Finset.univ _ fun o _ => log_height_bound o).2] at h0
    rw [← h0]
    refine Finset.sum_congr rfl fun o _ => ?_
    rw [valuation_val_mul 𝒢.z (valuation_commutes_with_aeval_algebraic_independence_derivations_2 𝒢.z _ hy _).1 (show 𝒢.D (j i) ((ξ ∘ f) o) ∈ 𝒢.z.A from h_ih_result_5 (f o)),
      (valuation_commutes_with_aeval_algebraic_independence_derivations_2 𝒢.z _ hy _).2, hxf, mul_comm]
    rfl
  have height_bound_bilinear : ∀ l, A i l = ∑ t, A i (.inl t) * V t l := fun l => by
    simpa [Matrix.mul_apply] using congrFun (congrFun mem_v_all i) l
  have hu := jacobian_nonsingular_independence hT (fun i' hi => (hP' i' hi).2.2.1)
    (fun l => 𝒢.z.val (𝒢.D (j i) (ξ l)) - A i l) (fun j' => ?_) (fun i' hi => ?_) (fun k => ?_)
  · funext l
    exact sub_eq_zero.1 (congrFun hu l)
  · rw [← hj, 𝒢.dual, show A i (.inl (e j')) = (1 : Matrix (Fin s) (Fin s) F) i j' from congrFun (congrFun hA1 i) j']
    by_cases h : i = j'
    · subst h
      simp [ring_hom_preserves_one_discriminant_height_main]
    · simp [h, valuation_zero_at_zero_valuation_residue_field_approximation]
  · simp only [sub_mul, Finset.sum_sub_distrib, hdiff (local_deriv_bound e i') (P i') (element_in_b i' hi), zero_sub, neg_eq_zero]
    exact (Finset.sum_congr rfl fun o _ => mul_comm _ _).trans ((hP' i' hi).2.2.2 i)
  · have hA : ∑ l, A i l * aeval x (pderiv l (ρ k)) = 0 :=
      (Finset.sum_congr rfl fun l _ => by rw [height_bound_bilinear l]).trans (derivative_sum_vanishes_polynomial_rename_combined_map hT _ k)
    simp only [sub_mul, Finset.sum_sub_distrib, hA, sub_zero]
    exact hdiff id (ρ k) (hzρ k)

end bounded_height_framework.V.height_bound_roth_theorem
