import Proofs.homogenize_linear_map
import Proofs.valuation_transcendence_2
import Proofs.valuation_ring_evaluation

noncomputable section
namespace bounded_height_framework.filter_structure_shift_lift_convexity.valuation_filtration_transcendence
open valuation_derivation_degree.V Polynomial IntermediateField IsLocalRing Module

variable {K L : Type} [Field K] [Field L] [Algebra K L] (W : ValuationSubring K) (f : L)

def filtered_submodule_def_valuation_filtration_transcendence (n : ℕ) : Submodule W L where
  carrier := {x | x ∈ bounded_element_submodule (n • (monomial_weight K f)⁻) ∧ ∀ V ∈ relevant_valuations_set W f, x ∈ V.V}
  add_mem' ha hb := ⟨add_mem ha.1 hb.1, fun V hV => add_mem (ha.2 V hV) (hb.2 V hV)⟩
  zero_mem' := ⟨zero_mem _, fun V _ => zero_mem _⟩
  smul_mem' c x hx := ⟨(bounded_element_submodule _).smul_mem (c : K) hx.1, fun V hV => by
    change (c : K) • x ∈ V.V
    rw [Algebra.smul_def]; exact mul_mem ((V.above c).2 c.2) (hx.2 V hV)⟩

theorem filtered_submodule_mem_iff_valuation_filtration_transcendence {n : ℕ} {x : L} : x ∈ filtered_submodule_def_valuation_filtration_transcendence W f n ↔ x ∈ bounded_element_submodule (n • (monomial_weight K f)⁻) ∧ ∀ V ∈ relevant_valuations_set W f, x ∈ V.V := Iff.rfl

theorem add_valuation_filtration_transcendence {x y : L} {p q : K[X]} (hp : trace_represented_by_polynomial f x p) (hq : trace_represented_by_polynomial f y q) : trace_represented_by_polynomial f (x + y) (p + q) := by
  rw [trace_represented_by_polynomial, map_add, IntermediateField.coe_add, hp, hq, map_add]

theorem smul_valuation_filtration_transcendence {x : L} {p : K[X]} (hp : trace_represented_by_polynomial f x p) (c : K) : trace_represented_by_polynomial f (c • x) (c • p) := by
  have e : c • x = (algebraMap K K⟮f⟯ c) • x := (algebraMap_smul K⟮f⟯ c x).symm
  rw [trace_represented_by_polynomial, e, LinearMap.map_smul, smul_eq_mul, IntermediateField.coe_mul, hp, map_smul, Algebra.smul_def]
  rfl

theorem mul_by_f {x : L} {p : K[X]} (hp : trace_represented_by_polynomial f x p) : trace_represented_by_polynomial f (f * x) (X * p) := by
  have e : f * x = (AdjoinSimple.gen K f) • x := rfl
  rw [trace_represented_by_polynomial, e, LinearMap.map_smul, smul_eq_mul, IntermediateField.coe_mul, hp, map_mul, aeval_X]
  rfl

theorem approximation_at_zero_zero_poly : trace_represented_by_polynomial f (0 : L) (0 : K[X]) := by simp [trace_represented_by_polynomial]

theorem approximation_uniqueness_valuation_filtration_transcendence (hf : Transcendental K f) {x : L} {p q : K[X]} (hp : trace_represented_by_polynomial f x p) (hq : trace_represented_by_polynomial f x q) :
    p = q := by
  have : aeval f (p - q) = 0 := by rw [map_sub, ← hp, ← hq, sub_self]
  by_contra hpq
  exact hf ⟨p - q, sub_ne_zero.2 hpq, this⟩

variable {d : ℕ} (β : Basis (Fin d) K⟮f⟯ L)

def T (n : ℕ) : Submodule (ResidueField W) (Fin d → (ResidueField W)[X]) where
  carrier := {v | ∃ x ∈ filtered_submodule_def_valuation_filtration_transcendence W f n, ∃ P : Fin d → W[X], (∀ a, trace_represented_by_polynomial f (x * β a) ((P a).map (algebraMap W K))) ∧
    v = fun a => (P a).map (residue W)}
  add_mem' := by
    rintro _ _ ⟨x, hx, P, hP, rfl⟩ ⟨y, hy, Q, hQ, rfl⟩
    refine ⟨x + y, add_mem hx hy, P + Q, fun a => ?_, by funext a; simp⟩
    rw [add_mul, Pi.add_apply, Polynomial.map_add]; exact add_valuation_filtration_transcendence f (hP a) (hQ a)
  zero_mem' := ⟨0, zero_mem _, 0, fun a => by simpa using approximation_at_zero_zero_poly (K := K) f, by funext a; simp⟩
  smul_mem' := by
    rintro c _ ⟨x, hx, P, hP, rfl⟩
    obtain ⟨c, rfl⟩ := residue_surjective c
    refine ⟨c • x, Submodule.smul_mem _ c hx, c • P, fun a => ?_, by funext a; simp [Polynomial.map_smul]⟩
    have := smul_valuation_filtration_transcendence f (hP a) (c : K)
    rw [Pi.smul_apply, Polynomial.map_smul]
    change trace_represented_by_polynomial f (((c : K) • x) * β a) _
    rwa [smul_mul_assoc]

variable [IsAlgClosed K] [transcendence_cone_data K L]

theorem filtration_monotone_valuation_filtration_transcendence {n : ℕ} (hf : f ≠ 0) : filtered_submodule_def_valuation_filtration_transcendence W f n ≤ filtered_submodule_def_valuation_filtration_transcendence W f (n + 1) := fun x hx =>
  ⟨frame_rank_monotone (fun P => by
    have := (valuation_nonzero_inverse (k := K) hf).nonneg_order_subring P
    simp only [Finsupp.smul_apply, nsmul_eq_mul, Nat.cast_succ]
    simp only [Finsupp.coe_zero, Pi.zero_apply] at this
    nlinarith) hx.1, hx.2⟩

theorem f_in_inverse_valuation_ring (hf : f ≠ 0) : f ∈ bounded_element_submodule ((monomial_weight K f)⁻) := mem_bounded_iff_valuation_bound.2 fun P => by
  rw [valuation_nonzero_inverse hf P]; exact le_max_right _ _

theorem mul_f_shifts_filtration {n : ℕ} (hf : f ≠ 0) (hfc : ∀ V ∈ relevant_valuations_set W f, f ∈ V.V) {x : L} (hx : x ∈ filtered_submodule_def_valuation_filtration_transcendence W f n) :
    f * x ∈ filtered_submodule_def_valuation_filtration_transcendence W f (n + 1) := by
  refine ⟨?_, fun V hV => mul_mem (hfc V hV) (hx.2 V hV)⟩
  have := divisor_shift_mul (f_in_inverse_valuation_ring f hf) hx.1
  rwa [add_comm, ← succ_nsmul] at this

theorem T_monotone_valuation_filtration_transcendence {n : ℕ} (hf : f ≠ 0) : T W f β n ≤ T W f β (n + 1) := by
  rintro _ ⟨x, hx, P, hP, rfl⟩; exact ⟨x, filtration_monotone_valuation_filtration_transcendence W f hf hx, P, hP, rfl⟩

theorem X_smul_advances_T {n : ℕ} (hf : f ≠ 0) (hfc : ∀ V ∈ relevant_valuations_set W f, f ∈ V.V) {v} (frame_derivative_formula : v ∈ T W f β n) :
    (X : (ResidueField W)[X]) • v ∈ T W f β (n + 1) := by
  obtain ⟨x, hx, P, hP, rfl⟩ := frame_derivative_formula
  refine ⟨f * x, mul_f_shifts_filtration W f hf hfc hx, fun a => X * P a, fun a => ?_, by funext a; simp⟩
  rw [Polynomial.map_mul, Polynomial.map_X, mul_assoc]; exact mul_by_f f (hP a)

theorem T_degree_bound (hf : Transcendental K f)
    (nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat : ∀ x, x ∈ integral_closure_gen_valuation_ring_axioms (⊤ : Subring K) f⁻¹ ↔ ∀ Q : place_type_measure_minkowski_constructions K L, Q.1 f⁻¹ ≤ 1 → Q.1 x ≤ 1)
    (pred_trace : ∀ x ∈ integral_closure_gen_valuation_ring_axioms (⊤ : Subring K) f⁻¹, ∃ q : K[X], trace_represented_by_polynomial f⁻¹ x q)
    {C : ℕ} (hC : ∀ a, β a ∈ bounded_element_submodule (C • (monomial_weight K f)⁻)) {n : ℕ} {v} (frame_derivative_formula : v ∈ T W f β n) (a : Fin d) :
    (v a).natDegree ≤ n + C := by
  obtain ⟨x, hx, P, hP, rfl⟩ := frame_derivative_formula
  have hm : x * β a ∈ bounded_element_submodule ((n + C) • (monomial_weight K f)⁻) := by
    rw [add_smul]; exact divisor_shift_mul hx.1 (hC a)
  refine (natDegree_map_le).trans ?_
  rw [← natDegree_map_eq_of_injective (f := algebraMap W K) Subtype.val_injective]
  exact transcendental_degree_bound_valuation_filtration_transcendence hf nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat pred_trace hm (hP a)

end bounded_height_framework.filter_structure_shift_lift_convexity.valuation_filtration_transcendence
