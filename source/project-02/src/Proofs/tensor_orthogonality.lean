import Proofs.valuation_ring_membership
import Proofs.tensor_product_valuation_factors

namespace bounded_height_framework.filter_structure_shift_lift_convexity
open valuation_derivation_degree.V IsLocalRing Polynomial integral_closure_valuation_membership TensorProduct
namespace tensor_residue_decomposition
variable {K L : Type} [Field K] [Field L] [Algebra K L] {W : ValuationSubring K}

variable [IsAlgClosed K] [CharZero K] [transcendence_cone_data K L] {m k : ℕ} {Q : Fin m → place_type_measure_minkowski_constructions K L} {d : Derivation K L L}
  {Δ : geometric_setup_linear_recurrence_and_polynomial_bounds K L m}

omit [Algebra K L] [IsAlgClosed K] [CharZero K] [transcendence_cone_data K L] in
theorem phi_false_equals_f : Δ.φ false = Δ.f := rfl

omit [Algebra K L] [IsAlgClosed K] [CharZero K] [transcendence_cone_data K L] in
theorem phi_true_equals_f_inverse : Δ.φ true = Δ.f⁻¹ := rfl

theorem shift_flow_instance (h : has_canonical_property) {R : Subring K} (hd : d ≠ 0) (hq : ∀ q : ℚ, (q : K) ∈ R)
    (g : Δ.good_function_structure_probabilistic_independence_bounds R Q d k) (Ω : Type) [Field Ω] [IsAlgClosed Ω] [Algebra R Ω]
    (le : ∀ b, Δ.ring R b ≤ gen R (Set.range fun x : _ × _ => Δ.e x.1 / Δ.u x.2)) :
    Nontrivial (Ω ⊗[R] Δ.ring R false) ∧
    ∀ ε : ∀ b, Ω ⊗[R] Δ.ring R b, Algebra.TensorProduct.map (AlgHom.id R Ω) (gen_inclusion (le false)) (ε false) =
      Algebra.TensorProduct.map (AlgHom.id R Ω) (gen_inclusion (le true)) (ε true) → ∃ ω : Ω, ∀ b, ε b = ω ⊗ₜ 1 := by
  obtain ⟨W, hR, ψ, h1, h2⟩ := (h.finite_cover_val_subring K).1 R Ω (algebraMap R Ω)
  have hW : ∀ q : ℚ, (q : K) ∈ W := fun q => hR (hq q)
  obtain ⟨_, c⟩ := valuation_ring_hom_factors_through_residue ψ fun a => (h2 a).2
  replace c : ∀ a : R, algebraMap (ResidueField W) Ω (residue W ⟨a, hR a.2⟩) = algebraMap R Ω a :=
    fun a => (c _).trans (h1 a)
  obtain ⟨_, c'⟩ := subring_inclusion_algebra_instance hR
  obtain ⟨s1, s2⟩ := (h.lift_to_QD K L).2 m Q d k Δ
  obtain ⟨s, hs, s1⟩ := s1 R g
  have eq := (h.canonical K L W hW m Q d k Δ hd (s1 _ (hs.trans hR))).1
  obtain ⟨-, ne, inv, -⟩ := h.closure K L W hW _ g.tr
  have tuple_x : ∀ b, relevant_valuations_set W (Δ.φ b) = relevant_valuations_set W Δ.f := fun b => by
    cases b
    · rw [phi_false_equals_f]
    · rw [phi_true_equals_f_inverse, inv]
  have hV : ∀ b, ∀ V ∈ relevant_valuations_set W Δ.f, ∀ x ∈ Δ.ring W.toSubring b, x ∈ V.V := fun b V hV x hx =>
    adic_subring_le_valuation_ring V.above ((tuple_x b).ge hV).1 ((eq b).le hx)
  refine mid hR c (relevant_valuations_set W Δ.f) ne (fun b => Set.range fun i => Δ.e i / Δ.u b) _ le hV (fun V v x hx =>
    (gen_le_iff (C := V.V.toSubring)).2 ⟨fun a ha => (V.above a).2 (hR ha), by
      rintro _ ⟨⟨i, b⟩, rfl⟩; exact hV b V v _ (mem_gen_of_mem_set ⟨i, rfl⟩)⟩ hx) (fun b => ?_) fun x hx y hy e => ?_
  · obtain ⟨e, he⟩ := s2 R W.toSubring g hR c' (Set.range fun i => Δ.e i / Δ.u b) (by
      cases b
      exacts [.inl rfl, .inr (.inl rfl)])
    refine matrix_inverse_extension hR c _ _ (hV b) (fun x hx r => ?_) c' e he
    obtain ⟨a, ha, y, hy, e⟩ := elements_are_fractions h.1 hW (phi_b_transcendental g b) ((eq b).le hx) fun V v => r V ((tuple_x b).le v)
    exact ⟨a, ha, y, (eq b).ge hy, e⟩
  · have hx := (eq false).le hx
    have hy := (eq true).le hy
    rw [phi_false_equals_f] at hx
    rw [phi_true_equals_f_inverse] at hy
    exact equal_residues_constant h.1 hW g.tr hx hy e

end tensor_residue_decomposition
open tensor_residue_decomposition

theorem main_theorem_10 (h : has_canonical_property) : orthogonality_idempotent_trichotomy := by
  intro K L _ _ _ _ _ _ m Q d k Δ R hd hq g Ω _ _ le
  obtain ⟨twisted_coeval_term, H⟩ := shift_flow_instance h hd hq g (AlgebraicClosure Ω) le
  let ι := IsScalarTower.toAlgHom R Ω (AlgebraicClosure Ω)
  refine ⟨(Algebra.TensorProduct.map ι (AlgHom.id R (Δ.ring R false))).toRingHom.domain_nontrivial,
    fun ε hε e => ?_⟩
  have nat : ∀ b x, Algebra.TensorProduct.map (AlgHom.id R _) (gen_inclusion (le b))
      (Algebra.TensorProduct.map ι (AlgHom.id R (Δ.ring R b)) x) = Algebra.TensorProduct.map ι (AlgHom.id R _)
        (Algebra.TensorProduct.map (AlgHom.id R Ω) (gen_inclusion (le b)) x) := fun b x => by
    induction x with
    | tmul ω x => rfl
    | add x y hx hy => simp only [map_add, hx, hy]
  obtain ⟨ω, hω⟩ := H (fun b => Algebra.TensorProduct.map ι (AlgHom.id R _) (ε b)) (by rw [nat, nat, e])
  have : IsIdempotentElem ω := (algebraMap _ (AlgebraicClosure Ω ⊗[R] Δ.ring R false)).injective (by
    have := (hε false).map (Algebra.TensorProduct.map ι (AlgHom.id R (Δ.ring R false)))
    rw [hω] at this
    rw [map_mul]
    exact this)
  refine (IsIdempotentElem.iff_eq_zero_or_one.1 this).imp (fun e b => poly_map_injective (Ω := AlgebraicClosure Ω) ?_)
    fun e b => poly_map_injective (Ω := AlgebraicClosure Ω) ?_
  · rw [map_zero]; exact (hω b).trans (by rw [e, zero_tmul])
  · rw [map_one]; exact (hω b).trans (by rw [e]; rfl)

end bounded_height_framework.filter_structure_shift_lift_convexity
