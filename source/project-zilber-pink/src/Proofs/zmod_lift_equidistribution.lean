module
public import Proofs.mod_reduction_gauss_sum
public import Proofs.mod_discrepancy_bound
public import Proofs.uniform_fiber_cardinality

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace additive_combinatorics_sieve
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.normed_smul_metric_space entropy_decomposition_determinant.probabilistic_independence_bounds.independent_family_measure

def indexed_zmod_type {σ : Type} (P n : ℕ) (v : σ → ℕ) : (Fin n × σ) ⊕ σ → Type := Sum.elim (fun _ => ZMod P) fun α => ZMod (v α)

instance indexed_zmod_fintype_instance {σ : Type} (P n : ℕ) (v : σ → ℕ) [NeZero P] [∀ α, NeZero (v α)] :
    ∀ i, Fintype (indexed_zmod_type P n v i)
  | .inl _ => (inferInstance : Fintype (ZMod P))
  | .inr α => (inferInstance : Fintype (ZMod (v α)))

def lift_to_indexed_zmod {σ : Type} {q : σ → ℕ} (P n : ℕ) (Ω v : σ → ℕ) (X : ∀ α, saturation_set → ZMod (q α))
    (p_adic_condition : saturation_set → Fin n → σ → ZMod P) : ∀ i, saturation_set → indexed_zmod_type P n v i
  | .inl (k, α) => fun ω => real_span_lie P (inv_apply_2 (X α)) ω + p_adic_condition ω k α
  | .inr α => mod_reduction_by_division (Ω α) (v α) (X α)

theorem lift_preserves_property_single {q Ω v : ℕ} [NeZero q] [NeZero v] (hq : q = Ω * v) {X : saturation_set → ZMod q} (hX : proper_analytic_action_data X) :
    proper_analytic_action_data (mod_reduction_by_division Ω v X) := by
  show proper_analytic_action_data ((fun x : ZMod q => (((x.val / Ω : ℕ)) : ZMod v)) ∘ X)
  exact hX.comp (zmod_division_map_property hq)

theorem lift_preserves_property_family {σ : Type} [Fintype σ] [DecidableEq σ] {q Ω v : σ → ℕ} [∀ α, NeZero (q α)]
    [∀ α, NeZero (v α)] (hq : ∀ α, q α = Ω α * v α) {X : ∀ α, saturation_set → ZMod (q α)} (hX : proper_analytic_action_data fun ω α => X α ω) :
    proper_analytic_action_data fun ω α => mod_reduction_by_division (Ω α) (v α) (X α) ω := by
  show proper_analytic_action_data ((fun (x : ∀ α, ZMod (q α)) α => ((((x α).val / Ω α : ℕ)) : ZMod (v α))) ∘ fun ω α => X α ω)
  exact hX.comp (product_map_preserves_property_additive_combinatorics_sieve (f := fun α (x : ZMod (q α)) => (((x.val / Ω α : ℕ)) : ZMod (v α)))
    fun α => zmod_division_map_property (hq α))

theorem shifted_count_bound_additive_combinatorics_sieve {q P : ℕ} [NeZero q] {X : saturation_set → ZMod q} (hX : proper_analytic_action_data X) {joint_eigenvector : saturation_set → ℤ}
    (hW : ∀ ω, 0 ≤ joint_eigenvector ω ∧ joint_eigenvector ω < P) :
    probability_x (fun ω => real_span_lie P (inv_apply_2 (coprimality_of_Z_up X joint_eigenvector)) ω ≠ real_span_lie P (inv_apply_2 X) ω + (joint_eigenvector ω : ZMod P)) ≤ (P : ℝ) / q := by
  have key : ∀ ω, ¬ (q < (X ω).val + P) → real_span_lie P (inv_apply_2 (coprimality_of_Z_up X joint_eigenvector)) ω = real_span_lie P (inv_apply_2 X) ω + (joint_eigenvector ω : ZMod P) := by
    intro ω hω
    obtain ⟨h0, h1⟩ := hW ω
    obtain ⟨w, hw⟩ := Int.eq_ofNat_of_zero_le h0
    have hwP : w < P := by rw [hw] at h1; exact_mod_cast h1
    have hlt : (X ω).val + w < q := by omega
    have complex_sign_to_zmod2 : (X ω + ((w : ℤ) : ZMod q)).val = (X ω).val + w := by
      rw [Int.cast_natCast, ZMod.val_add, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega : w < q),
        Nat.mod_eq_of_lt hlt]
    simp only [real_span_lie, inv_apply_2, coprimality_of_Z_up, hw, complex_sign_to_zmod2]
    push_cast
    try ring
  have hcard : (Finset.univ.filter (fun c : ZMod q => q < c.val + P)).card ≤ P := by
    have h := Finset.card_le_card_of_injOn (s := Finset.univ.filter (fun c : ZMod q => q < c.val + P))
      (t := Finset.Ico (q - P) q) (fun c => c.val) (fun c hc => by
        simp at hc ⊢
        exact ⟨by omega, ZMod.val_lt c⟩) (fun a _ b _ h => ZMod.val_injective q h)
    rw [Nat.card_Ico] at h
    exact h.trans (by omega)
  calc probability_x (fun ω => real_span_lie P (inv_apply_2 (coprimality_of_Z_up X joint_eigenvector)) ω ≠ real_span_lie P (inv_apply_2 X) ω + (joint_eigenvector ω : ZMod P))
      ≤ probability_x (fun ω => q < (X ω).val + P) := modular_update_probability.density_monotone_equidistribution_zeta_properties_3 fun ω hω => by
        by_contra h
        exact hω (key ω h)
    _ = ∑ c ∈ Finset.univ.filter (fun c : ZMod q => q < c.val + P), probability_x (fun ω => X ω = c) := by
        convert loc_expectation_finite_sum hX.1 (fun c : ZMod q => q < c.val + P) (fun ω => Finset.mem_univ _) using 2
        ext c
        simp
    _ = (Finset.univ.filter (fun c : ZMod q => q < c.val + P)).card * (1 / (q : ℝ)) := by
        rw [Finset.sum_congr rfl (fun c _ => hX.2 c), Finset.sum_const, nsmul_eq_mul, ZMod.card]
    _ ≤ P * (1 / (q : ℝ)) := by
        gcongr
    _ = P / q := by ring

theorem independent_extension_exists {σ : Type} [Fintype σ] [DecidableEq σ] {q : σ → ℕ} [∀ α, NeZero (q α)] {P n : ℕ}
    [NeZero P] {X : ∀ α, saturation_set → ZMod (q α)} (hX : proper_analytic_action_data fun ω α => X α ω) {p_adic_condition : saturation_set → Fin n → σ → ZMod P}
    (hi : Indep (fun ω α => X α ω) p_adic_condition) (k : Fin n) :
    ∃ g : equiv_relabeling_as_monodromy_matrix, (∀ α, loc_action g (X α) = coprimality_of_Z_up (X α) fun ω => ((p_adic_condition ω k α).val : ℤ)) ∧ loc_action g p_adic_condition = p_adic_condition := by
  obtain ⟨g, hg1, hg2⟩ := exists_adjusted_element hX hi
    (fun w => Equiv.addRight (fun α => ((((w k α).val : ℤ)) : ZMod (q α))))
  refine ⟨g, fun α => ?_, hg2⟩
  funext ω
  exact congrFun (congrFun hg1 ω) α

theorem joint_independence_from_slice {σ : Type} [Fintype σ] [DecidableEq σ] {q : σ → ℕ} [∀ α, NeZero (q α)] {P n : ℕ}
    [NeZero P] {X : ∀ α, saturation_set → ZMod (q α)} {p_adic_condition : saturation_set → Fin n → σ → ZMod P}
    (h : proper_analytic_action_data (pair_height_add (fun ω α => X α ω) p_adic_condition)) : mutually_independent fun α => pair_height_add (X α) fun ω k => p_adic_condition ω k α := by
  let e : ((∀ α, ZMod (q α)) × (Fin n → σ → ZMod P)) ≃ ∀ α, ZMod (q α) × (Fin n → ZMod P) :=
    { toFun := fun p α => (p.1 α, fun k => p.2 k α)
      invFun := fun y => (fun α => (y α).1, fun k α => (y α).2 k)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hu : proper_analytic_action_data fun ω α => (X α ω, fun k => p_adic_condition ω k α) := equiv_preserves_valid_config h e
  exact (indep_pi_iff.mp hu).2

theorem shifted_family_equidistributed {σ : Type} [Fintype σ] [DecidableEq σ] {q Ω v : σ → ℕ} [∀ α, NeZero (q α)] (P : ℕ)
    {X : ∀ α, saturation_set → ZMod (q α)} (hX : proper_analytic_action_data fun ω α => X α ω) :
    mutually_independent fun α => pair_height_add (real_span_lie P (inv_apply_2 (X α))) (mod_reduction_by_division (Ω α) (v α) (X α)) := by
  exact composition_preserves_property_additive_combinatorics_sieve (indep_pi_iff.mp hX).2
    (fun α (x : ZMod (q α)) => ((((x.val : ℤ)) : ZMod P), (((x.val / Ω α : ℕ)) : ZMod (v α))))

theorem factorization_equidistribution {σ : Type} [Fintype σ] [DecidableEq σ] {q Ω v : σ → ℕ} [∀ α, NeZero (q α)]
    [∀ α, NeZero (v α)] (hq : ∀ α, q α = Ω α * v α) {P n : ℕ} [NeZero P] {X : ∀ α, saturation_set → ZMod (q α)}
    {p_adic_condition : saturation_set → Fin n → σ → ZMod P} (h : proper_analytic_action_data (pair_height_add (fun ω α => X α ω) p_adic_condition)) :
    mutually_independent (lift_to_indexed_zmod P n Ω v X p_adic_condition) ∧ (∀ k α, proper_analytic_action_data (lift_to_indexed_zmod P n Ω v X p_adic_condition (.inl (k, α)))) ∧
      ∀ α, proper_analytic_action_data (lift_to_indexed_zmod P n Ω v X p_adic_condition (.inr α)) := by
  have h_det_unit : proper_analytic_action_data fun ω α => X α ω := joint_valid_implies_component_valid h
  let S : ((∀ α, ZMod (q α)) × (Fin n → σ → ZMod P)) ≃ ((∀ α, ZMod (q α)) × (Fin n → σ → ZMod P)) :=
    { toFun := fun p => (p.1, fun k α => (((p.1 α).val : ℤ) : ZMod P) + p.2 k α)
      invFun := fun p => (p.1, fun k α => p.2 k α - (((p.1 α).val : ℤ) : ZMod P))
      left_inv := fun p => Prod.ext rfl (funext fun k => funext fun α => by simp)
      right_inv := fun p => Prod.ext rfl (funext fun k => funext fun α => by simp) }
  have h1 : proper_analytic_action_data (pair_height_add (fun ω α => X α ω) fun ω k α => real_span_lie P (inv_apply_2 (X α)) ω + p_adic_condition ω k α) := equiv_preserves_valid_config h S
  obtain ⟨-, hU, h_ae_linear⟩ := indep_pair_iff_probabilistic_independence_bounds_3.mp h1
  have hD := lift_preserves_property_family hq h_det_unit
  have h_indep_mod_reduction : Indep (fun ω α => mod_reduction_by_division (Ω α) (v α) (X α) ω)
      (fun ω k α => real_span_lie P (inv_apply_2 (X α)) ω + p_adic_condition ω k α) :=
    h_ae_linear.mono (fun ω ω' hω => funext fun α => by
      have hα := congrFun hω α
      simp only at hα
      simp only [mod_reduction_by_division, hα]) (Z_independent_of_itself _)
  have h2 := indep_pair_iff_probabilistic_independence_bounds_3.mpr ⟨hD, hU, h_indep_mod_reduction⟩
  let R : ((∀ α, ZMod (v α)) × (Fin n → σ → ZMod P)) ≃ ∀ i, indexed_zmod_type P n v i :=
    { toFun := fun p i => match i with
        | .inl (k, α) => p.2 k α
        | .inr α => p.1 α
      invFun := fun y => (fun α => y (.inr α), fun k α => y (.inl (k, α)))
      left_inv := fun _ => rfl
      right_inv := fun y => by
        funext i
        rcases i with ⟨k, α⟩ | α <;> rfl }
  have h3 := equiv_preserves_valid_config h2 R
  have e : (fun ω i => lift_to_indexed_zmod P n Ω v X p_adic_condition i ω) = fun ω => R (pair_height_add (fun ω α => mod_reduction_by_division (Ω α) (v α) (X α) ω)
      (fun ω k α => real_span_lie P (inv_apply_2 (X α)) ω + p_adic_condition ω k α) ω) := by
    funext ω i
    rcases i with ⟨k, α⟩ | α <;> rfl
  have h4 : proper_analytic_action_data fun ω i => lift_to_indexed_zmod P n Ω v X p_adic_condition i ω := by
    rw [e]
    exact h3
  obtain ⟨hu, hind⟩ := indep_pi_iff.mp h4
  exact ⟨hind, fun k α => hu (.inl (k, α)), fun α => hu (.inr α)⟩

theorem mutually_independent.equidistribution_transfer_additive_combinatorics_sieve {σ : Type} [Fintype σ] {Γ Δ : σ → Type} {Z : ∀ α, saturation_set → Γ α} {Y : ∀ α, saturation_set → Δ α}
    (h : mutually_independent Z) (hY : ∀ α, measurable_wrt (Y α) (Z α)) : mutually_independent Y := by
  obtain ⟨g, I, hd, hI⟩ := h.exists_disjoint_pair
  have hloc : ∀ α, Loc (Y α) := fun α => (h.1 α).pair_relation_base (hY α)
  have h1 : mutually_independent fun α => loc_action g (Y α) := by
    refine mutually_indep_of_disjoint_supports (I := I) (fun α => ?_) hd
    exact depends_on_rename (hI α) (fun ω ω' hω => hY α _ _ hω)
  refine ⟨hloc, fun c => ?_⟩
  have key := h1.2 c
  have homogeneous_form_eval_diophantine_approximation_main_2 : Loc fun ω => ∀ α, Y α ω = c α := (Loc.iInf_mem_x hloc).comp (fun y : ∀ α, Δ α => ∀ α, y α = c α)
  rw [show (fun ω => ∀ α, loc_action g (Y α) ω = c α) = loc_action g (fun ω => ∀ α, Y α ω = c α) from rfl,
    prob_action_invariant g homogeneous_form_eval_diophantine_approximation_main_2] at key
  rw [key]
  refine Finset.prod_congr rfl fun α _ => ?_
  rw [show (fun ω => loc_action g (Y α) ω = c α) = loc_action g (fun ω => Y α ω = c α) from rfl]
  exact prob_action_invariant g (show Loc fun ω => Y α ω = c α from (hloc α).comp (fun y => y = c α))

theorem entropy_upper_bound_log_card {Γ : Type} [Fintype Γ] {Z : saturation_set → Γ} (h : Loc Z) : H Z ≤ Real.log (Fintype.card Γ) := by
  obtain ⟨I, hI⟩ := h
  rw [entropy_depends_on_restriction hI]
  exact holomorphic_function.entropy_upper_bound_log_card _

theorem entropy_shift_lower_bound {K : Type} [Field K] (W : admissible_structure_entropy_decomposition_determinant K) {P n : ℕ} [NeZero P] {boolean_formula : saturation_set → Fin n → ZMod P}
    (hW : proper_analytic_action_data boolean_formula) {E : saturation_set → ZMod P} (hE : Loc E) (hi : Indep boolean_formula E) :
    ((n : ℝ) - 2) * Real.log P ≤ fin_sum_inclusion (gamma_condition W boolean_formula) (gamma_condition W fun ω k => E ω + boolean_formula ω k) := by
  have log_witness_bound : 0 ≤ Real.log P :=
    Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne P))
  have h_det_is_unit_3 : proper_analytic_action_data fun ω k => E ω + boolean_formula ω k := (Indep.apply_equiv_x hW hi fun z => Equiv.addLeft fun _ : Fin n => z).1
  have three_div_sqrt_t : Loc boolean_formula := hW.1
  have subfield_gen_canonical_le : Loc fun ω k => E ω + boolean_formula ω k := h_det_is_unit_3.1
  have le_of_kernel : H boolean_formula = n * Real.log P := by rw [hW.H]; simp [Real.log_pow]
  have h_third_component_3 : H (fun ω k => E ω + boolean_formula ω k) = n * Real.log P := by rw [h_det_is_unit_3.H]; simp [Real.log_pow]
  have h_ring_hypothesis : H E ≤ Real.log P := by simpa [ZMod.card] using entropy_upper_bound_log_card hE
  have hHp : H (pair_height_add boolean_formula fun ω k => E ω + boolean_formula ω k) ≤ n * Real.log P + Real.log P := by
    calc H (pair_height_add boolean_formula fun ω k => E ω + boolean_formula ω k) ≤ H (pair_height_add boolean_formula E) :=
          entropy_deterministic_map (three_div_sqrt_t.pair_height_add hE) (fun ω ω' hω => by
            simp only [pair_height_add, Prod.mk.injEq] at hω ⊢
            refine ⟨hω.1, ?_⟩
            rw [hω.1, hω.2])
      _ = H boolean_formula + H E := hi.H
      _ ≤ n * Real.log P + Real.log P := by rw [le_of_kernel]; linarith
  have hd := dist_W_triangle_bound (W := W) three_div_sqrt_t subfield_gen_canonical_le
  have modular_difference_expression_derivative : dist (gamma_condition W boolean_formula) (gamma_condition W fun ω k => E ω + boolean_formula ω k) ≤ 2 * √(Real.log P) := by
    refine hd.trans ?_
    have a1 := Real.sqrt_le_sqrt (show H (pair_height_add boolean_formula fun ω k => E ω + boolean_formula ω k) - H (fun ω k => E ω + boolean_formula ω k) ≤
      Real.log P by linarith)
    have a2 := Real.sqrt_le_sqrt (show H (pair_height_add boolean_formula fun ω k => E ω + boolean_formula ω k) - H boolean_formula ≤ Real.log P by linarith)
    linarith
  have hsq : dist (gamma_condition W boolean_formula) (gamma_condition W fun ω k => E ω + boolean_formula ω k) ^ 2 ≤ 4 * Real.log P := by
    calc _ ≤ (2 * √(Real.log P)) ^ 2 := pow_le_pow_left₀ dist_nonneg modular_difference_expression_derivative 2
      _ = 4 * Real.log P := by rw [mul_pow, Real.sq_sqrt log_witness_bound]; ring
  have hip : fin_sum_inclusion (gamma_condition W boolean_formula) (gamma_condition W fun ω k => E ω + boolean_formula ω k) = (p_adic_norm_formula (gamma_condition W boolean_formula) ^ 2 +
      p_adic_norm_formula (gamma_condition W fun ω k => E ω + boolean_formula ω k) ^ 2 - dist (gamma_condition W boolean_formula) (gamma_condition W fun ω k => E ω + boolean_formula ω k) ^ 2) / 2 := rfl
  rw [hip, norm_sq_W_eq_H three_div_sqrt_t, norm_sq_W_eq_H subfield_gen_canonical_le, le_of_kernel, h_third_component_3]
  linarith

end additive_combinatorics_sieve
