module

public import Proofs.exponential_monotone_bounds
public import Proofs.bounded_lattice_norm_limit
import Proofs.uniform_bound_tagged_limits
import Proofs.scaling_tag_identities

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber

variable {A B ι κ : Type} [Fintype A] [Fintype B] [Fintype ι] [Fintype κ] (F : Flat)

namespace weighted_family
section
theorem norm_nonneg_tensor_product_filtration (e : weighted_family A) : 0 ≤ e.max_distance := Real.iSup_nonneg fun _ => norm_nonneg _
theorem norm_bounded_by_max_distance (e : weighted_family A) (l) : ‖e.d l‖ ≤ e.max_distance := le_ciSup (f := fun l => ‖e.d l‖)
    (Finite.bddAbove_range _) l
theorem mul_weight_eq_max (e : weighted_family A) (e' : weighted_family B) : (e.mul e').max_distance = max e.max_distance e'.max_distance := le_antisymm
    (Real.iSup_le (Sum.forall.2 ⟨fun l => (norm_bounded_by_max_distance e l).trans (le_max_left _ _),
    fun l => (norm_bounded_by_max_distance e' l).trans (le_max_right _ _)⟩) ((norm_nonneg_tensor_product_filtration e).trans (le_max_left _ _)))
    (max_le (Real.iSup_le (fun l => norm_bounded_by_max_distance (e.mul e') (.inl l)) (norm_nonneg_tensor_product_filtration _))
      (Real.iSup_le (fun l => norm_bounded_by_max_distance (e.mul e') (.inr l)) (norm_nonneg_tensor_product_filtration _)))
theorem pi_weight_le_sum {P : Type} [Fintype P] {A : P → Type} (e : ∀ p, weighted_family (A p)) : (iInf_mem_x e).max_distance ≤ ∑ p, (e
    p).max_distance := by
  have h0 : ∀ p, 0 ≤ (e p).max_distance := fun p => Real.iSup_nonneg fun _ => norm_nonneg _
  refine Real.iSup_le (fun l => ?_) (sum_nonneg fun p _ => h0 p)
  have h1 : ‖(e l.1).d l.2‖ ≤ (e l.1).max_distance := le_ciSup (f := fun l' => ‖(e l.1).d l'‖)
      (Finite.bddAbove_range _) l.2
  exact h1.trans (single_le_sum (f := fun p => (e p).max_distance) (fun p _ => h0 p) (mem_univ l.1))
theorem scalar_mul_weight (e : weighted_family A) {t : ℝ} (ht : 0 ≤ t) : (e.scaling t).max_distance = t * e.max_distance := by
  simp only [max_distance, scaling, norm_smul, Real.norm_of_nonneg ht]
  exact (Real.mul_iSup_of_nonneg ht _).symm
theorem abs_weight_eq_weight (e : weighted_family A) : e.swap_parity_below_bound.max_distance = e.max_distance := by simp [max_distance, swap_parity_below_bound, negate_second_coord,
    EuclideanSpace.norm_eq]
omit [Fintype A] in
private theorem refl_tensor_product_filtration (e : weighted_family A) : e.partial_hypotheses_bundle e := fun l => .inr ⟨l, rfl⟩
omit [Fintype A] in
private theorem loc_reflexive_tensor_product_filtration_2 (e : weighted_family A) : e.Loc e :=
  Loc.loc_criterion_via_map_and_valuation id (fun l' _ _ hx => hx l' rfl) (fun _ => 1) (constant_mem_kernel_submonoid 1) (fun _ _ => (one_mul
      _).symm)
    fun _ _ _ => le_rfl
omit [Fintype A] [Fintype B] in
private theorem mul_compat_tensor_product_filtration {e e' : weighted_family A} {f f' : weighted_family B} (h : e.partial_hypotheses_bundle e') (h' : f.partial_hypotheses_bundle f') :
    (e.mul f).partial_hypotheses_bundle (e'.mul f') :=
  Sum.forall.2 ⟨fun l => (h l).imp_right fun ⟨l', h⟩ => ⟨.inl l', h⟩,
    fun l => (h' l).imp_right fun ⟨l', h⟩ => ⟨.inr l', h⟩⟩
omit [Fintype A] [Fintype B] in
private theorem trunc_mul {e e' : weighted_family A} {f f' : weighted_family B} (h : e.Loc e') (h' : f.Loc f') :
    (e.mul f).Loc (e'.mul f') := by
  obtain ⟨K, hK, hT, hw⟩ := h; obtain ⟨K', hK', hT', hw'⟩ := h'
  refine ⟨fun x x' => K (fun l => x (.inl l)) (fun l => x' (.inl l)) * K' (fun l => x (.inr l))
      (fun l => x' (.inr l)),
    kernel_closed_under_multiplication (kernel_pullback hK id _ _ (fun v _ _ hx => hx (.inl v) rfl) (fun v _ _ hx => hx (.inl v)
        rfl))
      (kernel_pullback hK' id _ _ (fun v _ _ hx => hx (.inr v) rfl) (fun v _ _ hx => hx (.inr v) rfl)),
    fun ω x => ?_, fun ω x x' h0 h1 => ?_⟩
  · exact (congrArg₂ (· * ·) (hT ω.1 _) (hT' ω.2 _)).trans ((sum_split_sum_type_circuit_complexity_encoding_2 (X := (e'.mul f').X)
      (fun y => K _ y * e'.T ω.1 y) fun y => K' _ y * f'.T ω.2 y).symm.trans
        (sum_congr rfl fun _ _ => mul_mul_mul_comm _ _ _ _))
  · rw [mul_eval_add, mul_eval_add]
    exact add_le_add (hw ω.1 _ _ (left_ne_zero_of_mul h0) (left_ne_zero_of_mul h1))
      (hw' ω.2 _ _ (right_ne_zero_of_mul h0) (right_ne_zero_of_mul h1))
omit [Fintype A] in
theorem structure_dominance_transitive_closure.identity_2 (e : weighted_family A) : e.structure_dominance_transitive_closure e := Relation.ReflTransGen.refl
omit [Fintype A] in
theorem structure_dominance_transitive_closure.trans {e e' e'' : weighted_family A} (h : e.structure_dominance_transitive_closure e') (h' : e'.structure_dominance_transitive_closure e'') : e.structure_dominance_transitive_closure e'' :=
    Relation.ReflTransGen.trans h h'
theorem structure_dominance_transitive_closure.of_factorization {e e' : weighted_family A} (h : e'.L → e.L) (hd : ∀ l, e'.d l = e.d (h l))
    (hn : ∀ l, e.d l = 0 ∨ ∃ l', e'.d l' = e.d l) (f : ∀ l, e.X l → ℚ) (r : ∀ l, e.X (h l) → e'.X l)
    (hT : ∀ ω z, e.T ω z = (∏ l, f l (z l)) * e'.T ω fun l => r l (z (h l)))
    (hw : ∀ ω z, e.T ω z ≠ 0 → e.step_integral z ≤ e'.step_integral fun l => r l (z (h l))) : e.structure_dominance_transitive_closure e' := by
  refine .single (step_membership_below.2 ⟨hn, Loc.loc_criterion_via_map_and_valuation (fun x l => r l (x (h l))) ?_ (fun x => ∏ l, f l (x
      l)) ?_ hT hw⟩)
  · intro l' x₁ x₂ hx; rw [hx (h l') (hd l').symm]
  · exact kernel_closed_under_finite_product _ fun l _ => kernel_well_defined_on_fibers_weight_system_pairing.lift_zero_mem (z := e.d l) fun x₁ x₂ _ _ h1 _ => by rw [h1 l rfl]
theorem structure_dominance_transitive_closure.preimage_2 {e e' : weighted_family A} (h : e.structure_dominance_transitive_closure e') (f : B → A) : (e.preimage_2 f).structure_dominance_transitive_closure (e'.preimage_2 f) :=
    h.lift (·.preimage_2 f) fun _ _ ho ⟨K, hK, hT, hw⟩ => ⟨ho, K, hK, fun ω => hT (f ω), fun ω => hw (f
    ω)⟩
theorem structure_dominance_transitive_closure.up {e e' : weighted_family A} (h : e.structure_dominance_transitive_closure e') {c c' : ℝ} (hc : c ≤ c') : (e.up c).structure_dominance_transitive_closure (e'.up c') :=
    (h.lift (·.up c) fun _ _ ho ⟨K, hK, hT, hw⟩ => ⟨ho, K, hK, hT, fun ω x x' h1 h2 => by
    simpa [valuation_of_shifted_locus] using hw ω x x' h1 h2⟩).trans (.single (step_membership_below.2 ⟨refl_tensor_product_filtration _, Loc.loc_criterion_via_map_and_valuation id
      (fun l' _ _ hx => hx l' rfl) (fun _ => 1) (constant_mem_kernel_submonoid 1) (fun _ _ => (one_mul _).symm)
      fun _ x _ => by
        exact (valuation_of_shifted_locus e' c x).trans_le ((by linarith : e'.step_integral x + c ≤ e'.step_integral x + c').trans_eq
            (valuation_of_shifted_locus e' c' x).symm)⟩))
theorem structure_dominance_transitive_closure.mul {e e' : weighted_family A} {f f' : weighted_family B} (h : e.structure_dominance_transitive_closure e') (h' : f.structure_dominance_transitive_closure f') : (e.mul f).structure_dominance_transitive_closure
    (e'.mul f') := (h.lift (·.mul f) fun _ _ ho hl => ⟨mul_compat_tensor_product_filtration ho (refl_tensor_product_filtration f), trunc_mul hl
    (loc_reflexive_tensor_product_filtration_2 f)⟩).trans
    (h'.lift (e'.mul ·) fun _ _ ho hl => ⟨mul_compat_tensor_product_filtration (refl_tensor_product_filtration e') ho, trunc_mul (loc_reflexive_tensor_product_filtration_2 e') hl⟩)
theorem structure_dominance_transitive_closure.swap_parity_below_bound {e e' : weighted_family A} (h : e.structure_dominance_transitive_closure e') : e.swap_parity_below_bound.structure_dominance_transitive_closure e'.swap_parity_below_bound := h.lift (·.swap_parity_below_bound) fun _ _ ho
    ⟨K, hK, hT, hw⟩ => ⟨fun l => (ho l).imp
    (fun h => (congrArg negate_second_coord h).trans negate_second_coord_at_zero_is_zero) fun ⟨l', h⟩ => ⟨l', congrArg negate_second_coord h⟩, K,
      kernel_pullback hK negate_second_coord id id (fun v _ _ hx => hx v rfl) (fun v _ _ hx => hx v rfl), hT, hw⟩
theorem structure_dominance_transitive_closure.scaling {e e' : weighted_family A} (h : e.structure_dominance_transitive_closure e') {t : ℝ} (ht : 0 ≤ t) : (e.scaling t).structure_dominance_transitive_closure (e'.scaling t)
    := h.lift (·.scaling t) fun e₁ e₂ ho ⟨K, hK, hT, hw⟩ => ⟨fun l => (ho l).imp
    (fun h => (congrArg (t • ·) h).trans (smul_zero t)) fun ⟨l', h⟩ => ⟨l', congrArg (t • ·) h⟩, K,
      kernel_pullback hK (t • ·) id id (fun v _ _ hx => hx v rfl) (fun v _ _ hx => hx v rfl), hT,
        fun ω x x' h1 h2 => (valuation_of_scaled_locus e₁ t x).trans_le ((mul_le_mul_of_nonneg_left (hw ω x x' h1
            h2) ht).trans_eq
          (valuation_of_scaled_locus e₂ t x').symm)⟩

private theorem equiv_of_trivial_data (e : weighted_family A) (hd : ∀ l, e.d l = 0) (hw : ∀ x, e.step_integral x = 0) (φ : (∀ l,
    e.X l) ≃ A)
    (hT : ∀ ω x, e.T ω x = Z_F_family (φ x = ω)) : e.witt_vector_construction := by
  refine ⟨.single (step_membership_below.2 ⟨fun l => .inl (hd l), Loc.loc_criterion_via_map_and_valuation (fun x _ => φ x) (fun _ x₁ x₂ hx
      => ?_)
    (fun _ => 1) (constant_mem_kernel_submonoid 1) (fun ω x => by rw [hT, one_mul]; rfl) fun _ x _ => by rw [hw]; simp
        [step_integral, pair_bounded]⟩),
    .single (step_membership_below.2 ⟨fun _ => .inl rfl, Loc.loc_criterion_via_map_and_valuation (fun z => φ.symm (z ())) (fun l' z₁ z₂ hz
        => ?_)
      (fun _ => 1) (constant_mem_kernel_submonoid 1) (fun ω z => by rw [hT, one_mul]; erw [φ.apply_symm_apply]; rfl)
        fun _ z _ => by rw [hw]; simp [step_integral, pair_bounded]⟩)⟩
  · rw [funext fun l => hx l (by simp [hd, pair_bounded])]
  · rw [hz () (by simp [hd, pair_bounded])]

theorem equiv_product_type : ((pair_bounded A).mul (pair_bounded B)).witt_vector_construction := equiv_of_trivial_data _ (Sum.forall.2 ⟨fun _ =>
    rfl, fun _ => rfl⟩)
    (fun _ => by simp only [step_integral]; rw [sum_eq_zero fun l _ => by cases l <;> rfl]; simp [mul, pair_bounded])
    ⟨fun x => (x (.inl ()), x (.inr ())), fun p => Sum.rec (fun _ => p.1) (fun _ => p.2),
      fun x => funext (Sum.forall.2 ⟨fun _ => rfl, fun _ => rfl⟩), fun _ => rfl⟩ fun ω x => by
    show _ = Z_F_family ((x (.inl ()), x (.inr ())) = ω)
    simp only [mul, pair_bounded, Z_F_family, Prod.ext_iff]; split_ifs <;> simp_all [Prod.ext_iff]
theorem dependent_product_equivalence_property {P : Type} [Fintype P] [DecidableEq P] (A : P → Type) [∀ p, Fintype (A p)] :
    (iInf_mem_x fun p => pair_bounded (A p)).witt_vector_construction := equiv_of_trivial_data _ (fun _ => rfl) (fun _ => by simp [step_integral, iInf_mem_x,
                pair_bounded])
    ⟨fun x p => x ⟨p, ()⟩, fun a l => a l.1, fun _ => rfl, fun _ => rfl⟩
    fun ω x => by
      show _ = Z_F_family ((fun p => x ⟨p, ()⟩) = ω); simp only [iInf_mem_x, pair_bounded, Z_F_family, prod_boole]
      congr 1; exact propext ⟨fun h => funext fun i => h i (mem_univ i), fun h i _ => congrFun h i⟩
theorem equiv_neg_type : (pair_bounded A).swap_parity_below_bound.witt_vector_construction := equiv_of_trivial_data _ (fun _ => negate_second_coord_at_zero_is_zero) (fun _ => by
    simp [step_integral, swap_parity_below_bound, pair_bounded]) (Equiv.funUnique Unit A)
    fun _ _ => rfl
theorem equiv_smul_type (t : ℝ) : ((pair_bounded A).scaling t).witt_vector_construction := equiv_of_trivial_data _ (fun _ => smul_zero t)
    (fun _ => by simp [step_integral, scaling, pair_bounded])
    (Equiv.funUnique Unit A) fun _ _ => rfl
end
end weighted_family

theorem bilinear_form_congr {s : ℝ} {t t' u u' : weighted_family A} (h : t.structure_dominance_transitive_closure t') (h' : u.structure_dominance_transitive_closure u') : (pair_height_add s t u).structure_dominance_transitive_closure
    (pair_height_add s t' u') := (pair_respects h h' _).up _
theorem matrix_form_congr {s : ℝ} {b b' : κ → weighted_family A} {a a' : ι → weighted_family A} (h : ∀ k, (b k).structure_dominance_transitive_closure (b' k))
    (h' : ∀ i, (a i).structure_dominance_transitive_closure (a' i)) (m : Matrix κ ι ℚ) : (onepoint_action s b a m).structure_dominance_transitive_closure (onepoint_action s b' a' m) :=
        (pair_respects (weighted_family.map_preserves_tensor_product_filtration h) (weighted_family.map_preserves_tensor_product_filtration h') _).up _
theorem matrix_form_equiv_invariance (e : B ≃ A) (s G : ℝ) (b : κ → weighted_family A) (a : ι → weighted_family A) (m : Matrix κ ι ℚ) :
    (onepoint_action s (fun k => (b k).preimage_2 e) (fun i => (a i).preimage_2 e) m).ex F G = (onepoint_action s b a m).ex F G
        := by
  unfold onepoint_action
  rw [Fintype.card_congr e]
  congr 2
  refine pair_reindex_invariant s (weighted_family.fromBlocks_2 b) (weighted_family.fromBlocks_2 a) (Prod.map id e) (Prod.map id e) fun f =>
    Fintype.sum_equiv ((Equiv.refl κ).prodCongr e) _ _ fun β =>
      Fintype.sum_equiv ((Equiv.refl ι).prodCongr e) _ _ fun α => ?_
  simp only [Prod.map, id]
  congr 2
  exact propext e.injective.eq_iff.symm
theorem matrix_form_unit_reduction (s G : ℝ) (t u : weighted_family A) :
    (onepoint_action s (fun _ : Unit => t) (fun _ : Unit => u) 1).ex F G = (pair_height_add s t u).ex F G := by
  convert flat_instance_indexed_norm_entropy_fiber.morphism_preserves_exponent F G (ex_single_le_canonical (s := s) (fun _ : Unit => t) (fun _ : Unit => u)
      () () 1)
    (canonical_le_ex_single (s := s) (fun _ : Unit => t) (fun _ : Unit => u) () ()) using 3
  ext ⟨⟩ ⟨⟩; simp
theorem bilinear_form_trivial_expectation [Nonempty A] {s : ℝ} (hs : 0 ≤ s) (G : ℝ) :
    (pair_height_add s (weighted_family.pair_bounded A) (weighted_family.pair_bounded A)).ex F G = 1 := by
  classical
  let y : Unit ⊕ Unit → grid_pair := Sum.elim (fun _ => 0 + !₂[0, s]) fun _ => 0
  have hU (z : Unit ⊕ Unit → A) : (flat_instance_indexed_norm_entropy_fiber.lift_mul_invariance A y).T z = if z (.inl ()) = z (.inr ()) then 1 else 0 :=
    if_congr ⟨fun h => h _ _, fun h => by rintro (_ | _) (_ | _) <;> simp [h]⟩ rfl rfl
  have hL (c c' : A) : ∑ β, ∑ α, (if β = α then (1 : ℚ) else 0) * (if c = β then 1 else 0) *
      (if c' = α then 1 else 0) = if c = c' then 1 else 0 := by simp [eq_comm]
  have hV : Flat.eval_subst_valuation y = s := by
    rw [range_eq_2 y ![!₂[0, s], 0] (by simp [y, Set.union_comm]), length_two_points]
    simp [EuclideanSpace.norm_eq, Real.sqrt_sq hs]
  have h0 : (flat_instance_indexed_norm_entropy_fiber.lift_mul_invariance A y).T ≠ 0 := fun h => by
    have := (hU fun _ => Classical.arbitrary A).symm.trans (congrFun h _); simp at this
    exact one_ne_zero this
  rw [pair_height_add, flat_instance_indexed_norm_entropy_fiber.ex_shift_by_constant, flat_instance_indexed_norm_entropy_fiber.morphism_preserves_exponent F G (b := flat_instance_indexed_norm_entropy_fiber.lift_mul_invariance A y), flat_instance_indexed_norm_entropy_fiber.ex_eq_exp_when_nonzero F G h0, flat_instance_indexed_norm_entropy_fiber.constant_map_entropy_formula,
      hV,
    ← Real.exp_add, neg_div, neg_add_cancel, Real.exp_zero]
  all_goals
    refine .of_factorization id (fun _ => rfl) (fun _ _ => 1) (Sum.rec (fun _ => id) fun _ => id)
      (fun z => ?_) fun z _ => by rw [bifunctor_section_eval]; simp [weighted_family.step_integral, weighted_family.pair_bounded, flat_instance_indexed_norm_entropy_fiber.lift_mul_invariance, flat_instance_indexed_norm_entropy_fiber.step_integral]
  · rw [prod_const_one, one_mul]; exact Eq.symm ((hU _).trans (hL _ _).symm)
  · rw [prod_const_one, one_mul]; exact (hU _).trans (hL _ _).symm
theorem matrix_form_scaling_invariance (hF : F.diophantine_approximation_main_3) {t : ℝ} (ht : 0 < t) (s G : ℝ) (b : κ → weighted_family A) (a : ι → weighted_family
    A)
    (m : Matrix κ ι ℚ) : (onepoint_action (t * s) (fun k => (b k).scaling t) (fun i => (a i).scaling t) m).ex F
        (t * G) =
      (onepoint_action s b a m).ex F G := by
  rw [← flat_instance_indexed_norm_entropy_fiber.ex_scale_invariant F hF (onepoint_action s b a m) ht]
  congr 1
  have e : (!₂[0, t * s] : grid_pair) = t • !₂[0, s] := by ext i; fin_cases i <;> simp
  have key {y y' w w' c c'} (hy : y = y') (hw : w = w') (hc : c = c') :
      (onepoint_action s b a m).update_fields y w c = (onepoint_action s b a m).update_fields y' w' c' := by subst hy hw hc; rfl
  refine key (funext ?_) (funext ?_) ?_
  · rintro ((_ | l) | (_ | l))
    · show (0 : grid_pair) + !₂[0, t * s] = t • ((0 : grid_pair) + !₂[0, s]); rw [e, smul_add, smul_zero]
    · show t • _ + !₂[0, t * s] = t • (_ + !₂[0, s]); rw [e, smul_add]; rfl
    · exact (smul_zero t).symm
    · rfl
  · rintro ((_ | l) | (_ | l)) <;> first | rfl | exact funext fun o => o.rec (mul_zero t).symm fun
      _ => rfl
  · show 0 + 0 + -(t * s * _) = t * (0 + 0 + -(s * _))
    ring
omit [Fintype A] in
private theorem prod_neg_commute (a : ι → weighted_family A) : (weighted_family.fromBlocks_2 a).swap_parity_below_bound = weighted_family.fromBlocks_2 fun i => (a i).swap_parity_below_bound := by
  simp only [weighted_family.fromBlocks_2, weighted_family.swap_parity_below_bound]; congr 1; funext o; cases o <;> simp [weighted_family.negate_second_coord_at_zero_is_zero]
theorem matrix_form_duality {F F' : Flat} (h : flat_second_coordinate_negation_equivalence F F') (s G : ℝ) (b : κ → weighted_family A) (a : ι → weighted_family A)
    (m : Matrix κ ι ℚ) : (onepoint_action s b a m).ex F' G =
      (onepoint_action s (fun i => (a i).swap_parity_below_bound) (fun k => (b k).swap_parity_below_bound) m.transpose).ex F G := by
  unfold onepoint_action
  rw [flat_instance_indexed_norm_entropy_fiber.ex_shift_by_constant, flat_instance_indexed_norm_entropy_fiber.ex_shift_by_constant, flat_instance_indexed_norm_entropy_fiber.ex_equiv_flat_reindex h, neg_s_symmetry, prod_neg_commute, prod_neg_commute, ex_pair_negation_symmetry, neg_neg]
  congr 3; funext α β; congr 1; exact propext eq_comm
theorem subadditivity_of_ex_measure {s R G : ℝ} (hs : 0 ≤ s) (b : κ → weighted_family A) (a : ι → weighted_family A) (m : Matrix κ ι ℚ)
    (hb : ∀ k, (b k).max_distance ≤ R) (ha : ∀ i, (a i).max_distance ≤ R) (hR : 0 ≤ R) (hG : s + 4 * R ≤ G) (h0 : 0 <
        G) :
    (onepoint_action s b a m).ex F G ≤ ∑ k, ∑ i, (pair_height_add s (b k) (a i)).ex F G := ex_sum_decomposition_bound F b a hs
        m hR (fun k l => (weighted_family.norm_bounded_by_max_distance _ l).trans (hb k))
    (fun i l => (weighted_family.norm_bounded_by_max_distance _ l).trans (ha i)) hG h0

variable {S C R : Type} {𝒜 : S → Type} [∀ σ, Fintype (𝒜 σ)]

theorem ultrafilter_limit_exists_indexed_norm_entropy_fiber_4 (𝒰 : Ultrafilter S) {s : ℝ} (hs : 0 < s) (u : C → ∀ σ, weighted_family (𝒜 σ)) (t : R → ∀
    σ, weighted_family (𝒜 σ))
    (hu : vanishing_weight_condition (𝒰 : Filter S) u) (ht : vanishing_weight_condition (𝒰 : Filter S) t)
    (hb : ∀ c r, ∃ B : ℝ, ∀ᶠ σ in (𝒰 : Filter S), (pair_height_add s (t r σ) (u c σ)).ex F s ≤ B) :
    ∃ r : finite_generation_bound C R, asymptotic_convergence_condition F 𝒰 s u t r ∧ r.good_shift_structure := by
  refine tagged_matrix_limit_convergence.exists_ring_homomorphism hs hu ht
    (fun b a m => (ultrafilter_limit_ennreal 𝒰 fun σ => (tagged_matrix_limit_convergence.iterate_next s u t b a m σ).ex F s).toNNReal) fun b a m =>
        ?_
  obtain ⟨B, hB⟩ := tagged_matrix_limit_convergence.bounded_absolute_value_of_bilinear_form hs hu ht hb b a m
  have h := tendsto_to_supremum 𝒰 hB
  unfold tagged_matrix_limit_convergence.structure_good_function
  rwa [Real.coe_toNNReal _ (ge_of_tendsto h (Eventually.of_forall fun σ => flat_instance_indexed_norm_entropy_fiber.ex_nonneg_flat_instance_energy_3 F s _))]

theorem asymptotic_convergence_condition.one_2 {𝒰 : Filter S} {s : ℝ} {u : C → ∀ σ, weighted_family (𝒜 σ)} {t : R → ∀ σ, weighted_family (𝒜 σ)} {r :
    finite_generation_bound C R}
    (h : asymptotic_convergence_condition F 𝒰 s u t r) (c : C) (k : R) :
    Tendsto (fun σ => (pair_height_add s (t k σ) (u c σ)).ex F s) 𝒰 (𝓝 (r.one_2 ⟨k, 0⟩ ⟨c, 0⟩)) := by
  have h0 : ∀ {A} (e : weighted_family A), e.up 0 = e := fun e => by cases e; simp [weighted_family.up]
  have := h (fun _ : Unit => ⟨k, 0⟩) (fun _ : Unit => ⟨c, 0⟩) 1
  simp only [mul_zero, neg_zero, h0, matrix_form_unit_reduction] at this
  exact this

theorem asymptotic_convergence_condition.congr {𝒰 : Filter S} {s : ℝ} (hs : 0 < s) {u u' : C → ∀ σ, weighted_family (𝒜 σ)} {t t' : R → ∀
    σ, weighted_family (𝒜 σ)}
    {r : finite_generation_bound C R} (h : asymptotic_convergence_condition F 𝒰 s u t r) (hu : ∀ c, ∀ᶠ σ in 𝒰, (u c σ).Eqv (u' c σ))
    (ht : ∀ k, ∀ᶠ σ in 𝒰, (t k σ).Eqv (t' k σ)) : asymptotic_convergence_condition F 𝒰 s u' t' r := by
  intro ι κ _ _ b a m
  refine (h b a m).congr' ?_
  filter_upwards [eventually_all.2 fun i => hu (a i).c, eventually_all.2 fun k => ht (b k).c] with
      σ h1 h2
  exact flat_instance_indexed_norm_entropy_fiber.morphism_preserves_exponent F s (matrix_form_congr (fun k => (h2 k).1.up le_rfl) (fun i => (h1 i).1.up le_rfl)
      m)
    (matrix_form_congr (fun k => (h2 k).2.up le_rfl) (fun i => (h1 i).2.up le_rfl) m)

def Tag.cell_complex_map {C C' : Type} (f : C → C') : Tag C →o Tag C' := ⟨Tag.map f, fun _ _ h => ⟨congrArg f
    h.1, h.2⟩⟩

theorem asymptotic_convergence_condition.pull {𝒰 : Filter S} {s : ℝ} {u : C → ∀ σ, weighted_family (𝒜 σ)} {t : R → ∀ σ, weighted_family (𝒜 σ)} {r :
    finite_generation_bound C R}
    (h : asymptotic_convergence_condition F 𝒰 s u t r) {C' R' : Type} (f : C' → C) (g : R' → R) :
    asymptotic_convergence_condition F 𝒰 s (u ∘ f) (t ∘ g) (r.pull (Tag.cell_complex_map f) (Tag.cell_complex_map g)) := fun b a m => h (Tag.map g
        ∘ b) (Tag.map f ∘ a) m

theorem asymptotic_convergence_condition.swap_parity_below_bound {F F' : Flat} (hm : flat_second_coordinate_negation_equivalence F F') {𝒰 : Filter S} {s : ℝ} {u : C → ∀ σ, weighted_family (𝒜
    σ)}
    {t : R → ∀ σ, weighted_family (𝒜 σ)} {r : finite_generation_bound C R} (h : asymptotic_convergence_condition F 𝒰 s u t r) :
    asymptotic_convergence_condition F' 𝒰 s (fun k σ => (t k σ).swap_parity_below_bound) (fun c σ => (u c σ).swap_parity_below_bound) r.swap_parity_below_bound := by
  intro ι κ _ _ b a m
  rw [matrix_norm_structure_indexed_norm_entropy_fiber.rmk_dual_spec]
  refine (h (Tag.neg_2 ∘ a) (Tag.neg_2 ∘ b) m.transpose).congr fun σ => ?_
  rw [matrix_form_duality hm]
  simp [Tag.neg_2, scaling_tag_identities.up_commutes_with_scaling_tag_identities, weighted_family.involution_is_idempotent, mul_neg]

end entropy_decomposition_determinant.indexed_norm_entropy_fiber
