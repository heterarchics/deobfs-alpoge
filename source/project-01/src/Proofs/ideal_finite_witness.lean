import Proofs.diophantine_implication_chains
import Proofs.good_point_field_iso
set_option autoImplicit false

open MvPolynomial Set IntermediateField ideal_saturation_main_theorems.bounded_degree_ideal_equigenericity

namespace ideal_saturation_main_theorems.D
open ideal_saturation_main_theorems.B ideal_saturation_main_theorems.B.basis_existence_decomposition
theorem polynomial_nor_bound.mk_word (o : extended_hypotheses_bundle) (sl : ring_automorphism_equality_from_ratios) {N n d : ℕ} {K Ω R : Type} [Field K] [CharZero K] [Field Ω] [Field R] [Algebra K Ω] [IsAlgClosure K Ω] [Algebra Ω R]
    [Algebra K R] [IsScalarTower K Ω R] (S : Finset K) (fg : (⊤ : IntermediateField ℚ K).FG) : ∃ s : Finset (Ideal (exponential_map_posdef N K)), ∀ I, (finite_bertini_kolmogorov_classification_2.bounded_degree_ideal n d S I ∧ ∃ (x : Fin N → R) (l : Fin N),
      good_point_bounded_degree_ideal_equigenericity (I.map (map (algebraMap K Ω))) x ∧ x l = 1) → ∃ J ∈ s, equigeneric_ideals K I J := by
  refine by_contra fun c => c ⟨∅, fun I₀ ⟨g₀, x₀, l₀, h₀, e₀⟩ => (c ?_).elim⟩
  have := IsAlgClosure.isAlgClosed K (K := Ω)
  have := charZero_of_injective_algebraMap (algebraMap K Ω).injective
  have : Finite (R ≃ₐ[Ω] R) := o.h_subst_to_finite_stab Ω R (o.sub K Ω R _ (adjoin K (range x₀)).val ((eval_composed_with_w_nonzero h₀ e₀ rfl).elim (g₀.2.2.1 _)) ((congrArg FG (arr_2 h₀.2)).mp (fg_adjoin_of_finite (finite_range x₀))) ⟨fun w =>
    isAlgebraic_algebraMap (⟨w, adjoin.mono Ω _ _ Subtype.range_coe.ge ((prod_type_decidable h₀).ge trivial)⟩ : adjoin Ω (range (adjoin K (range x₀)).val))⟩)
  refine val_compatibility (q := fun I W => ∃ (x : Fin N → R) (l : Fin N), good_point_bounded_degree_ideal_equigenericity (I.map (map (algebraMap K Ω))) x ∧ x l = 1 ∧ W = adjoin K (range x))
    (o.finiteness_statement_2 K Ω R (insert ((Nat.card (R ≃ₐ[Ω] R) : ℕ) : K)⁻¹ S) {W | ∃ I, finite_bertini_kolmogorov_classification_2.bounded_degree_ideal n d S I ∧ ∃ (x : Fin N → R) (l : Fin N),
      good_point_bounded_degree_ideal_equigenericity (I.map (map (algebraMap K Ω))) x ∧ x l = 1 ∧ W = adjoin K (range x)} (o.prop_fg_over_q K fg) (S.finite_toSet.insert _) this ?_ ?_)
    (fun I ⟨g, x, l, h, e⟩ => ⟨_, ⟨I, g, x, l, h, e, rfl⟩, x, l, h, e, rfl⟩) fun W J _ ⟨x, l, h, e, w⟩ => ⟨{J}, fun I _ ⟨x', l', h', e', w'⟩ => ⟨J, Finset.mem_singleton_self J, ?_⟩⟩
  · rintro _ ⟨I, -, x, l, h, e, rfl⟩
    obtain ⟨y, v⟩ := eval_composed_with_w_nonzero h e rfl
    exact ⟨(congrArg FG (arr_2 v.2)).mp (fg_adjoin_of_finite (finite_range y)), holds_commutation_under_algebra_map h e, prod_type_decidable h⟩
  · rintro _ ⟨I, g, x, l, h, e, rfl⟩ _ ⟨I', g', x', l', h', e', rfl⟩ O σ α β t i a u v
    exact sl N n d K Ω R S I I' x x' O σ α β g g' h h' (fun y m => t y (.inr m)) (mem_and_inv_mem_implies_reduction_nonzero O Nat.card_pos.ne' (t _ (.inl rfl))) i a
      fun i j => ⟨u _ (div_mem (subset_adjoin K _ ⟨i, rfl⟩) (subset_adjoin K _ ⟨j, rfl⟩)), v _ (div_mem (subset_adjoin K _ ⟨i, rfl⟩) (subset_adjoin K _ ⟨j, rfl⟩))⟩
  obtain ⟨y, v⟩ := eval_composed_with_w_nonzero h e w
  obtain ⟨y', v'⟩ := eval_composed_with_w_nonzero h' e' w'
  have k : ∀ I : Ideal (exponential_map_posdef N K), I.map (map (algebraMap K K)) = I := fun I => (congrArg (Ideal.map · I) (RingHom.ext MvPolynomial.map_id)).trans I.map_id
  exact ⟨W, inferInstance, inferInstance, y', y, (k I).symm ▸ v', (k J).symm ▸ v⟩

theorem computable_height_bound_from_gauge_data : extended_hypotheses_bundle → finite_witness_set_for_chi_condition → minimal_prime_specialization → ring_automorphism_equality_from_ratios → finite_bertini_kolmogorov_classification_2.effective_bounded_finiteness := by
  intro o pb co sl N n d K _ _ S fg
  obtain ⟨c, hc⟩ := pb N n d K S fg
  obtain ⟨T, h⟩ := val_compatibility (r := equigeneric_ideals (AlgebraicClosure K)) c.finite_toSet hc fun χ _ _ _ =>
    (co N n K χ {I | nonzero_chi_with_trdeg_witness I χ} fun _ u => u).imp fun _ u I _ v => (u I v).imp fun _ w => ⟨w.1, w.2.2⟩
  refine val_compatibility T.finite_toSet h ?_
  rintro J I₀ - ⟨R, _, _, -, z, -, v⟩
  let _ : Algebra K R := ((algebraMap (AlgebraicClosure K) R).comp (algebraMap K _)).toAlgebra
  have : IsScalarTower K (AlgebraicClosure K) R := .of_algebraMap_eq' rfl
  refine (polynomial_nor_bound.mk_word (N := N) (n := n) (d := d) (Ω := AlgebraicClosure K) (R := R) o sl S fg).imp fun s u I g ⟨R', _, _, x, z', a, v'⟩ => u I ⟨g, ?_⟩
  obtain ⟨φ⟩ := main_assembly v' v
  obtain ⟨P, p, q, -⟩ := g.1.integral _ (algebraMap K (AlgebraicClosure K))
  obtain ⟨l, m⟩ := not_forall.1 (mt (q 1).2 ((Ideal.ne_top_iff_one P).1 p.ne_top))
  obtain ⟨b, e⟩ := hermitian_norm (l := l) a fun y => m ⟨1, by rw [pow_one, mul_one, a.1 _ 1 (isHomogeneous_X _ l), aeval_X, y]⟩
  exact ⟨_, l, sqrt_eight_lambda_eta φ b e⟩
end ideal_saturation_main_theorems.D
