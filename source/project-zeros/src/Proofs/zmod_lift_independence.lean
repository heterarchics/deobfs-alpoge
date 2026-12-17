module
public import Proofs.mod_reduction_gauss_sum
public import Proofs.mod_div_discrepancy
public import Proofs.fiber_cardinality_sieve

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

def lift_to_indexed_zmod {σ : Type} {q : σ → ℕ} (P n : ℕ) (Ω v : σ → ℕ) (X : ∀ α, product_finite_type → ZMod (q α))
    (valuation_and_derivative_properties : product_finite_type → Fin n → σ → ZMod P) : ∀ i, product_finite_type → indexed_zmod_type P n v i
  | .inl (k, α) => fun ω => slice_by_fixed_q P (lift_vec_to_O (X α)) ω + valuation_and_derivative_properties ω k α
  | .inr α => mod_reduction_by_division (Ω α) (v α) (X α)

theorem lift_preserves_property_single {q Ω v : ℕ} [NeZero q] [NeZero v] (hq : q = Ω * v) {X : product_finite_type → ZMod q} (hX : uniform_random_variable X) :
    uniform_random_variable (mod_reduction_by_division Ω v X) := by
  show uniform_random_variable ((fun x : ZMod q => (((x.val / Ω : ℕ)) : ZMod v)) ∘ X)
  exact hX.comp (zmod_division_map_property hq)

theorem lift_preserves_property_family {σ : Type} [Fintype σ] [DecidableEq σ] {q Ω v : σ → ℕ} [∀ α, NeZero (q α)]
    [∀ α, NeZero (v α)] (hq : ∀ α, q α = Ω α * v α) {X : ∀ α, product_finite_type → ZMod (q α)} (hX : uniform_random_variable fun ω α => X α ω) :
    uniform_random_variable fun ω α => mod_reduction_by_division (Ω α) (v α) (X α) ω := by
  show uniform_random_variable ((fun (x : ∀ α, ZMod (q α)) α => ((((x α).val / Ω α : ℕ)) : ZMod (v α))) ∘ fun ω α => X α ω)
  exact hX.comp (pi_map_surjective (f := fun α (x : ZMod (q α)) => (((x.val / Ω α : ℕ)) : ZMod (v α)))
    fun α => zmod_division_map_property (hq α))

theorem shifted_count_bound_additive_combinatorics_sieve {q P : ℕ} [NeZero q] {X : product_finite_type → ZMod q} (hX : uniform_random_variable X) {joint_eigenvector : product_finite_type → ℤ}
    (hW : ∀ ω, 0 ≤ joint_eigenvector ω ∧ joint_eigenvector ω < P) :
    probability_x (fun ω => slice_by_fixed_q P (lift_vec_to_O (shift_label X joint_eigenvector)) ω ≠ slice_by_fixed_q P (lift_vec_to_O X) ω + (joint_eigenvector ω : ZMod P)) ≤ (P : ℝ) / q := by
  have key : ∀ ω, ¬ (q < (X ω).val + P) → slice_by_fixed_q P (lift_vec_to_O (shift_label X joint_eigenvector)) ω = slice_by_fixed_q P (lift_vec_to_O X) ω + (joint_eigenvector ω : ZMod P) := by
    intro ω hω
    obtain ⟨h0, h1⟩ := hW ω
    obtain ⟨w, hw⟩ := Int.eq_ofNat_of_zero_le h0
    have hwP : w < P := by rw [hw] at h1; exact_mod_cast h1
    have hlt : (X ω).val + w < q := by omega
    have complex_sign_to_zmod2 : (X ω + ((w : ℤ) : ZMod q)).val = (X ω).val + w := by
      rw [Int.cast_natCast, ZMod.val_add, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega : w < q),
        Nat.mod_eq_of_lt hlt]
    simp only [slice_by_fixed_q, lift_vec_to_O, shift_label, hw, complex_sign_to_zmod2]
    push_cast
    try ring
  have hcard : (Finset.univ.filter (fun c : ZMod q => q < c.val + P)).card ≤ P := by
    have h := Finset.card_le_card_of_injOn (s := Finset.univ.filter (fun c : ZMod q => q < c.val + P))
      (t := Finset.Ico (q - P) q) (fun c => c.val) (fun c hc => by
        simp at hc ⊢
        exact ⟨by omega, ZMod.val_lt c⟩) (fun a _ b _ h => ZMod.val_injective q h)
    rw [Nat.card_Ico] at h
    exact h.trans (by omega)
  calc probability_x (fun ω => slice_by_fixed_q P (lift_vec_to_O (shift_label X joint_eigenvector)) ω ≠ slice_by_fixed_q P (lift_vec_to_O X) ω + (joint_eigenvector ω : ZMod P))
      ≤ probability_x (fun ω => q < (X ω).val + P) := modular_update_probability.entropy_monotone_in_event fun ω hω => by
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
    [NeZero P] {X : ∀ α, product_finite_type → ZMod (q α)} (hX : uniform_random_variable fun ω α => X α ω) {valuation_and_derivative_properties : product_finite_type → Fin n → σ → ZMod P}
    (hi : Indep (fun ω α => X α ω) valuation_and_derivative_properties) (k : Fin n) :
    ∃ g : equiv_relabeling_as_monodromy_matrix, (∀ α, loc_action g (X α) = shift_label (X α) fun ω => ((valuation_and_derivative_properties ω k α).val : ℤ)) ∧ loc_action g valuation_and_derivative_properties = valuation_and_derivative_properties := by
  obtain ⟨g, hg1, hg2⟩ := exists_adjusted_element hX hi
    (fun w => Equiv.addRight (fun α => ((((w k α).val : ℤ)) : ZMod (q α))))
  refine ⟨g, fun α => ?_, hg2⟩
  funext ω
  exact congrFun (congrFun hg1 ω) α

theorem joint_independence_from_slice {σ : Type} [Fintype σ] [DecidableEq σ] {q : σ → ℕ} [∀ α, NeZero (q α)] {P n : ℕ}
    [NeZero P] {X : ∀ α, product_finite_type → ZMod (q α)} {valuation_and_derivative_properties : product_finite_type → Fin n → σ → ZMod P}
    (h : uniform_random_variable (shifted_pair (fun ω α => X α ω) valuation_and_derivative_properties)) : mutually_independent fun α => shifted_pair (X α) fun ω k => valuation_and_derivative_properties ω k α := by
  let e : ((∀ α, ZMod (q α)) × (Fin n → σ → ZMod P)) ≃ ∀ α, ZMod (q α) × (Fin n → ZMod P) :=
    { toFun := fun p α => (p.1 α, fun k => p.2 k α)
      invFun := fun y => (fun α => (y α).1, fun k α => (y α).2 k)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hu : uniform_random_variable fun ω α => (X α ω, fun k => valuation_and_derivative_properties ω k α) := indep_equiv_map h e
  exact (indep_pi_iff.mp hu).2

theorem shifted_family_equidistributed {σ : Type} [Fintype σ] [DecidableEq σ] {q Ω v : σ → ℕ} [∀ α, NeZero (q α)] (P : ℕ)
    {X : ∀ α, product_finite_type → ZMod (q α)} (hX : uniform_random_variable fun ω α => X α ω) :
    mutually_independent fun α => shifted_pair (slice_by_fixed_q P (lift_vec_to_O (X α))) (mod_reduction_by_division (Ω α) (v α) (X α)) := by
  exact injective_map_composition (indep_pi_iff.mp hX).2
    (fun α (x : ZMod (q α)) => ((((x.val : ℤ)) : ZMod P), (((x.val / Ω α : ℕ)) : ZMod (v α))))

theorem factorization_equidistribution {σ : Type} [Fintype σ] [DecidableEq σ] {q Ω v : σ → ℕ} [∀ α, NeZero (q α)]
    [∀ α, NeZero (v α)] (hq : ∀ α, q α = Ω α * v α) {P n : ℕ} [NeZero P] {X : ∀ α, product_finite_type → ZMod (q α)}
    {valuation_and_derivative_properties : product_finite_type → Fin n → σ → ZMod P} (h : uniform_random_variable (shifted_pair (fun ω α => X α ω) valuation_and_derivative_properties)) :
    mutually_independent (lift_to_indexed_zmod P n Ω v X valuation_and_derivative_properties) ∧ (∀ k α, uniform_random_variable (lift_to_indexed_zmod P n Ω v X valuation_and_derivative_properties (.inl (k, α)))) ∧
      ∀ α, uniform_random_variable (lift_to_indexed_zmod P n Ω v X valuation_and_derivative_properties (.inr α)) := by
  have h_det_unit : uniform_random_variable fun ω α => X α ω := indep_fst h
  let S : ((∀ α, ZMod (q α)) × (Fin n → σ → ZMod P)) ≃ ((∀ α, ZMod (q α)) × (Fin n → σ → ZMod P)) :=
    { toFun := fun p => (p.1, fun k α => (((p.1 α).val : ℤ) : ZMod P) + p.2 k α)
      invFun := fun p => (p.1, fun k α => p.2 k α - (((p.1 α).val : ℤ) : ZMod P))
      left_inv := fun p => Prod.ext rfl (funext fun k => funext fun α => by simp)
      right_inv := fun p => Prod.ext rfl (funext fun k => funext fun α => by simp) }
  have h1 : uniform_random_variable (shifted_pair (fun ω α => X α ω) fun ω k α => slice_by_fixed_q P (lift_vec_to_O (X α)) ω + valuation_and_derivative_properties ω k α) := indep_equiv_map h S
  obtain ⟨-, hU, h_ae_linear⟩ := indep_pair_iff_probabilistic_independence_bounds_3.mp h1
  have hD := lift_preserves_property_family hq h_det_unit
  have h_indep_mod_reduction : Indep (fun ω α => mod_reduction_by_division (Ω α) (v α) (X α) ω)
      (fun ω k α => slice_by_fixed_q P (lift_vec_to_O (X α)) ω + valuation_and_derivative_properties ω k α) :=
    h_ae_linear.mono (fun ω ω' hω => funext fun α => by
      have hα := congrFun hω α
      simp only at hα
      simp only [mod_reduction_by_division, hα]) (indep_self _)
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
  have h3 := indep_equiv_map h2 R
  have e : (fun ω i => lift_to_indexed_zmod P n Ω v X valuation_and_derivative_properties i ω) = fun ω => R (shifted_pair (fun ω α => mod_reduction_by_division (Ω α) (v α) (X α) ω)
      (fun ω k α => slice_by_fixed_q P (lift_vec_to_O (X α)) ω + valuation_and_derivative_properties ω k α) ω) := by
    funext ω i
    rcases i with ⟨k, α⟩ | α <;> rfl
  have h4 : uniform_random_variable fun ω i => lift_to_indexed_zmod P n Ω v X valuation_and_derivative_properties i ω := by
    rw [e]
    exact h3
  obtain ⟨hu, hind⟩ := indep_pi_iff.mp h4
  exact ⟨hind, fun k α => hu (.inl (k, α)), fun α => hu (.inr α)⟩

theorem mutually_independent.equidistribution_transfer_additive_combinatorics_sieve {σ : Type} [Fintype σ] {Γ Δ : σ → Type} {Z : ∀ α, product_finite_type → Γ α} {Y : ∀ α, product_finite_type → Δ α}
    (h : mutually_independent Z) (hY : ∀ α, measurable_wrt (Y α) (Z α)) : mutually_independent Y := by
  obtain ⟨g, I, hd, hI⟩ := h.cardinality_injection_bound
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

theorem entropy_upper_bound_log_card {Γ : Type} [Fintype Γ] {Z : product_finite_type → Γ} (h : Loc Z) : H Z ≤ Real.log (Fintype.card Γ) := by
  obtain ⟨I, hI⟩ := h
  rw [entropy_depends_on_restriction hI]
  exact gl_index_type.entropy_upper_bound_log_card _

theorem entropy_shift_lower_bound {K : Type} [Field K] (W : admissible_structure_entropy_decomposition_determinant K) {P n : ℕ} [NeZero P] {polynomial_function : product_finite_type → Fin n → ZMod P}
    (hW : uniform_random_variable polynomial_function) {E : product_finite_type → ZMod P} (hE : Loc E) (hi : Indep polynomial_function E) :
    ((n : ℝ) - 2) * Real.log P ≤ inner_product_form (kernel_quotient_path_construction W polynomial_function) (kernel_quotient_path_construction W fun ω k => E ω + polynomial_function ω k) := by
  have log_witness_bound : 0 ≤ Real.log P :=
    Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne P))
  have h_det_is_unit_2 : uniform_random_variable fun ω k => E ω + polynomial_function ω k := (Indep.rel_update hW hi fun z => Equiv.addLeft fun _ : Fin n => z).1
  have three_div_sqrt_t : Loc polynomial_function := hW.1
  have subfield_gen_canonical_le : Loc fun ω k => E ω + polynomial_function ω k := h_det_is_unit_2.1
  have le_of_kernel : H polynomial_function = n * Real.log P := by rw [hW.H]; simp [Real.log_pow]
  have h_third_component_3 : H (fun ω k => E ω + polynomial_function ω k) = n * Real.log P := by rw [h_det_is_unit_2.H]; simp [Real.log_pow]
  have h_ring_hypothesis : H E ≤ Real.log P := by simpa [ZMod.card] using entropy_upper_bound_log_card hE
  have hHp : H (shifted_pair polynomial_function fun ω k => E ω + polynomial_function ω k) ≤ n * Real.log P + Real.log P := by
    calc H (shifted_pair polynomial_function fun ω k => E ω + polynomial_function ω k) ≤ H (shifted_pair polynomial_function E) :=
          entropy_deterministic_map (three_div_sqrt_t.shifted_pair hE) (fun ω ω' hω => by
            simp only [shifted_pair, Prod.mk.injEq] at hω ⊢
            refine ⟨hω.1, ?_⟩
            rw [hω.1, hω.2])
      _ = H polynomial_function + H E := hi.H
      _ ≤ n * Real.log P + Real.log P := by rw [le_of_kernel]; linarith
  have hd := dist_W_triangle_bound (W := W) three_div_sqrt_t subfield_gen_canonical_le
  have modular_difference_expression_derivative : dist (kernel_quotient_path_construction W polynomial_function) (kernel_quotient_path_construction W fun ω k => E ω + polynomial_function ω k) ≤ 2 * √(Real.log P) := by
    refine hd.trans ?_
    have a1 := Real.sqrt_le_sqrt (show H (shifted_pair polynomial_function fun ω k => E ω + polynomial_function ω k) - H (fun ω k => E ω + polynomial_function ω k) ≤
      Real.log P by linarith)
    have a2 := Real.sqrt_le_sqrt (show H (shifted_pair polynomial_function fun ω k => E ω + polynomial_function ω k) - H polynomial_function ≤ Real.log P by linarith)
    linarith
  have hsq : dist (kernel_quotient_path_construction W polynomial_function) (kernel_quotient_path_construction W fun ω k => E ω + polynomial_function ω k) ^ 2 ≤ 4 * Real.log P := by
    calc _ ≤ (2 * √(Real.log P)) ^ 2 := pow_le_pow_left₀ dist_nonneg modular_difference_expression_derivative 2
      _ = 4 * Real.log P := by rw [mul_pow, Real.sq_sqrt log_witness_bound]; ring
  have hip : inner_product_form (kernel_quotient_path_construction W polynomial_function) (kernel_quotient_path_construction W fun ω k => E ω + polynomial_function ω k) = (norm_from_origin (kernel_quotient_path_construction W polynomial_function) ^ 2 +
      norm_from_origin (kernel_quotient_path_construction W fun ω k => E ω + polynomial_function ω k) ^ 2 - dist (kernel_quotient_path_construction W polynomial_function) (kernel_quotient_path_construction W fun ω k => E ω + polynomial_function ω k) ^ 2) / 2 := rfl
  rw [hip, norm_sq_W_eq_H three_div_sqrt_t, norm_sq_W_eq_H subfield_gen_canonical_le, le_of_kernel, h_third_component_3]
  linarith

end additive_combinatorics_sieve
