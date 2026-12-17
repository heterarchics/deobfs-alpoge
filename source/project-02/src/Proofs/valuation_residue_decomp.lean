import Proofs.integral_closure_valuation

namespace bounded_height_framework.filter_structure_shift_lift_convexity.tensor_residue_decomposition
open valuation_derivation_degree.V IsLocalRing Polynomial integral_closure_valuation_membership TensorProduct
variable {K L : Type} [Field K] [Field L] [Algebra K L] {W : ValuationSubring K}

noncomputable def additive_map_to_valuations (S : Set (lifted_valuation L W)) (C : Subring L) (h : ∀ V ∈ S, ∀ x ∈ C, x ∈ V.V) :
    C →+ ∀ V : S, V.1.residue_field_of_lift where
  toFun x V := V.1.subgroup_map x
  map_zero' := funext fun V => V.1.extend_valuation_zero
  map_add' x y := funext fun V => V.1.cast_zmod_add (h _ V.2 _ x.2) (h _ V.2 _ y.2)

theorem valuation_smul_module (V : lifted_valuation L W) (a : W) {x : L} (hx : x ∈ V.V) :
    V.subgroup_map (algebraMap K L a * x) = residue W a • V.subgroup_map x := by
  rw [V.cast_zmod_mul ((V.above _).2 a.2) hx, V.extend_valuation_algebra_map, Algebra.smul_def]

noncomputable def submodule_from_generated_set (S : Set (lifted_valuation L W)) (s : Set L) (h : ∀ V ∈ S, ∀ x ∈ gen W.toSubring s, x ∈ V.V) :
    Submodule (ResidueField W) (∀ V : S, V.1.residue_field_of_lift) :=
  { (additive_map_to_valuations S _ h).range with
    smul_mem' := by
      rintro c _ ⟨x, rfl⟩
      obtain ⟨a, rfl⟩ := residue_surjective c
      exact ⟨⟨_, mul_mem (algebra_map_mem_gen a.2) x.2⟩, funext fun V => valuation_smul_module V.1 a (h _ V.2 _ x.2)⟩ }

theorem submodule_membership_characterization_tensor_residue_decomposition {S : Set (lifted_valuation L W)} {s : Set L} {h : ∀ V ∈ S, ∀ x ∈ gen W.toSubring s, x ∈ V.V}
    {y : ∀ V : S, V.1.residue_field_of_lift} : y ∈ submodule_from_generated_set S s h ↔ ∃ x ∈ gen W.toSubring s, ∀ V : S, V.1.subgroup_map x = y V :=
  ⟨fun ⟨x, e⟩ => ⟨x, x.2, congrFun e⟩, fun ⟨x, hx, e⟩ => ⟨⟨x, hx⟩, funext e⟩⟩

theorem tensor_product_residue_map {R : Subring K} (hR : R ≤ W.toSubring) {Ω : Type} [Field Ω] [Algebra R Ω]
    [Algebra (ResidueField W) Ω]
    (c : ∀ a : R, algebraMap (ResidueField W) Ω (residue W ⟨a, hR a.2⟩) = algebraMap R Ω a)
    (S : Set (lifted_valuation L W)) (s : Set L) (h : ∀ V ∈ S, ∀ x ∈ gen R s, x ∈ V.V) :
    ∃ Φ : Ω ⊗[R] gen R s →+ Ω ⊗[ResidueField W] ∀ V : S, V.1.residue_field_of_lift, ∀ ω x, Φ (ω ⊗ₜ x) = ω ⊗ₜ fun V => V.1.subgroup_map x := by
  refine ⟨liftAddHom ((AddMonoidHom.compHom' (additive_map_to_valuations S _ h)).comp (LinearMap.toAddMonoidHom'.comp
    (TensorProduct.mk (ResidueField W) Ω _).toAddMonoidHom)) fun r ω x => ?_, fun ω x => rfl⟩
  change (r • ω) ⊗ₜ[ResidueField W] additive_map_to_valuations S _ h x = ω ⊗ₜ additive_map_to_valuations S _ h (r • x)
  rw [Algebra.smul_def r ω, ← c, ← Algebra.smul_def, smul_tmul]
  exact congrArg _ (funext fun V => (valuation_smul_module V.1 ⟨r, hR r.2⟩ (h _ V.2 _ x.2)).symm)

variable [IsAlgClosed K] [CharZero K] [transcendence_cone_data K L]

theorem elements_are_fractions (h : has_property_valuation_ring_axioms_7) (hW : ∀ q : ℚ, (q : K) ∈ W) {φ x : L} (hφ : Transcendental K φ)
    (hx : x ∈ integral_closure_gen_valuation_ring_axioms W.toSubring φ) (h0 : ∀ V ∈ relevant_valuations_set W φ, V.subgroup_map x = 0) :
    ∃ a : W, residue W a = 0 ∧ ∃ y ∈ integral_closure_gen_valuation_ring_axioms W.toSubring φ, x = algebraMap K L a * y := by
  obtain ⟨fin, ne, -, -, c1, -⟩ := h.closure K L W hW _ hφ
  choose a ha using fun V => ((h.basic K L W hW).2.2.1 V).2.1 x
  obtain ⟨V, hV, hm⟩ := Set.exists_max_image _ (fun V => W.valuation (a V)) fin ne
  obtain ⟨h1, h2⟩ := (c1 x).1 hx
  rcases eq_or_ne x 0 with rfl | x0
  · exact ⟨0, map_zero _, 0, zero_mem _, (mul_zero _).symm⟩
  have a0 : algebraMap K L (a V) ≠ 0 := fun e => x0 (by simpa [e] using ha V)
  have lt := (V.residue_hahn_series_zero_iff (h2 V hV)).1 (h0 V hV)
  rw [ha] at lt
  have mem := (V.V.valuation_le_one_iff _).1 lt.le
  refine ⟨⟨a V, (V.above _).1 mem⟩, ?_, algebraMap K L (a V)⁻¹ * x, (c1 _).2 ⟨mul_mem (algebra_map_mem_adjoin_phi trivial) h1,
    fun V' hV' => ?_⟩, by rw [map_inv₀, mul_inv_cancel_left₀ a0]⟩
  · apply (algebraMap (ResidueField W) V.residue_field_of_lift).injective
    rw [← V.extend_valuation_algebra_map, map_zero]
    exact (V.residue_hahn_series_zero_iff mem).2 lt
  · rw [← V'.V.valuation_le_one_iff, map_mul, ha, ← map_mul, ← map_mul, V'.V.valuation_le_one_iff, V'.above,
      ← W.valuation_le_one_iff, map_mul, map_inv₀]
    exact inv_mul_le_one_of_le₀ (hm V' hV') zero_le

theorem equal_residues_constant (h : has_property_valuation_ring_axioms_7) (hW : ∀ q : ℚ, (q : K) ∈ W) {f x y : L} (hf : Transcendental K f)
    (hx : x ∈ integral_closure_gen_valuation_ring_axioms W.toSubring f) (hy : y ∈ integral_closure_gen_valuation_ring_axioms W.toSubring f⁻¹) (e : ∀ V ∈ relevant_valuations_set W f, V.subgroup_map x = V.subgroup_map y) :
    ∃ c, ∀ V ∈ relevant_valuations_set W f, V.subgroup_map x = algebraMap (ResidueField W) V.residue_field_of_lift c := by
  obtain ⟨-, ⟨V₀, h₀⟩, inv, -⟩ := h.closure K L W hW _ hf
  obtain ⟨_, _, hc, hb, -⟩ := h.basic K L W hW
  have key : ∀ U : ValuationSubring L, ∃ φ ∈ ({f, f⁻¹} : Set L), φ ∈ U ∧ ∃ z ∈ integral_closure_gen_valuation_ring_axioms W.toSubring φ,
      ∀ V ∈ relevant_valuations_set W f, z ∈ V.V ∧ V.subgroup_map z = V.subgroup_map x := fun U => (U.mem_or_inv_mem f).elim
    (fun m => ⟨f, by simp, m, x, hx, fun V hV => ⟨adic_subring_le_valuation_ring V.above hV.1 hx, rfl⟩⟩)
    fun m => ⟨f⁻¹, by simp, m, y, hy, fun V hV => ⟨adic_subring_le_valuation_ring V.above (inv.ge hV).1 hy, (e V hV).symm⟩⟩
  have const : ∀ V ∈ relevant_valuations_set W f, ∃ c, algebraMap (ResidueField W) V.residue_field_of_lift c = V.subgroup_map x := fun V hV => by
    have := (hc V).1
    by_contra c
    have tr : Transcendental (ResidueField W) (V.subgroup_map x) := transcendental_iff_not_in_range.2 c
    obtain ⟨P, hP⟩ := exists_place_over_prime (t := (V.subgroup_map x)⁻¹) (fun c => tr (IsAlgebraic.inv_iff.1 c)) 0
    obtain ⟨φ, -, m, z, hz, hz'⟩ := key (tower_solution.ring ⟨V, P⟩)
    have le : P.1 (V.subgroup_map z) ≤ 1 := (((hb ⟨V, P⟩).2 z).2.1.1 (adic_subring_le_valuation_ring (hb _).1 m hz)).2
    rw [(hz' V hV).2] at le
    rw [map_zero, sub_zero, map_inv₀, inv_lt_one₀ (zero_lt_iff.2 ((_root_.map_ne_zero _).2
      fun e => c ⟨0, by rw [e, map_zero]⟩))] at hP
    exact hP.not_ge le
  obtain ⟨c, hc₀⟩ := const V₀ h₀
  obtain ⟨a, rfl⟩ := residue_surjective c
  have := h.connected K L W hW f hf {V ∈ relevant_valuations_set W f | V.subgroup_map x = algebraMap (ResidueField W) V.residue_field_of_lift (residue W a)}
    (Set.sep_subset _ _) ⟨V₀, h₀, hc₀.symm⟩ fun b b' m m' l => ⟨m', ?_⟩
  · exact ⟨_, fun V hV => (this.ge hV).2⟩
  obtain ⟨φ, hφ, h_not_row_op_closed, z, hz, hz'⟩ := key b.ring
  obtain ⟨l1, -, -, -, -, -, -, q_times_H1_times_exp_le_H1_pi, -⟩ := h.valuation_subring_set K L W hW f hf b.ring (hb b).1
  have r : ∀ V ∈ relevant_valuations_set W f, V.subgroup_map (z - algebraMap K L a) = V.subgroup_map x - algebraMap (ResidueField W) V.residue_field_of_lift (residue W a) :=
    fun V hV => by rw [V.red_sub (hz' V hV).1 ((V.above _).2 a.2), (hz' V hV).2, V.extend_valuation_algebra_map]
  have := ((q_times_H1_times_exp_le_H1_pi _ (hb b').1).1 l (z - algebraMap K L a) ((l1 φ hφ h_not_row_op_closed _).2 ⟨1, one_mem _, map_one _, by
    rw [one_mul]; exact sub_mem hz (algebra_map_mem_adjoin_phi a.2)⟩)).2 (((hb b).2 _).2.2.2
      ⟨sub_mem (hz' _ m.1).1 ((b.1.above _).2 a.2), by rw [r _ m.1, m.2, sub_self, map_zero]; exact zero_lt_one⟩)
  have lt := (((hb b').2 _).2.2.1 this).2
  obtain ⟨c, hc'⟩ := const _ m'
  rw [r _ m'] at lt
  rw [← valuation_ball_uniqueness b'.2 (a := c) (by rw [hc', sub_self, map_zero]; exact zero_lt_one) lt, hc']

end bounded_height_framework.filter_structure_shift_lift_convexity.tensor_residue_decomposition
