import Proofs.good_valuation_transfer
import Proofs.good_point_field_iso

set_option autoImplicit false

open MvPolynomial Set IntermediateField NumberField IsDedekindDomain ideal_saturation_main_theorems.bounded_degree_ideal_equigenericity

namespace ideal_saturation_main_theorems.B
open basis_existence_decomposition
theorem basis_existence_decomposition.mk_word (o : ambient_hypotheses_bundle_ambient_hypotheses_valuation_transfer) (iterated_power_tower_bounded_height_finiteness : finiteness_of_family_statement) (sl : ring_hom_equality_on_ratios) {N n d : ℕ} {K Ω R : Type} [Field K] [NumberField K] [Field Ω] [Field R] [Algebra K Ω] [IsAlgClosure K Ω] [Algebra Ω R]
    [Algebra K R] [IsScalarTower K Ω R] (S : Finset (HeightOneSpectrum (𝓞 K))) : ∃ s : Finset (Ideal (exponential_map_posdef N K)), ∀ I, (bounded_degree_ideal n d S I ∧ ∃ (x : Fin N → R) (l : Fin N),
      good_point_bounded_degree_ideal_equigenericity (I.map (map (algebraMap K Ω))) x ∧ x l = 1) → ∃ J ∈ s, equigeneric_ideals K I J := by
  refine by_contra fun c => c ⟨∅, fun I₀ ⟨g₀, x₀, l₀, h₀, e₀⟩ => (c ?_).elim⟩
  have := IsAlgClosure.isAlgClosed K (K := Ω)
  have := charZero_of_injective_algebraMap (algebraMap K Ω).injective
  have : Finite (R ≃ₐ[Ω] R) := o.h_subst_to_finite_stab Ω R (o.sub K Ω R _ (adjoin K (range x₀)).val ((eval_composed_with_w_nonzero h₀ e₀ rfl).elim (g₀.2.2.1 _)) ((congrArg FG (arr_2 h₀.2)).mp (fg_adjoin_of_finite (finite_range x₀))) ⟨fun w =>
    isAlgebraic_algebraMap (⟨w, adjoin.mono Ω _ _ Subtype.range_coe.ge ((prod_type_decidable h₀).ge trivial)⟩ : adjoin Ω (range (adjoin K (range x₀)).val))⟩)
  refine val_compatibility (q := fun I W => ∃ (x : Fin N → R) (l : Fin N), good_point_bounded_degree_ideal_equigenericity (I.map (map (algebraMap K Ω))) x ∧ x l = 1 ∧ W = adjoin K (range x))
    (iterated_power_tower_bounded_height_finiteness K Ω R {((Nat.card (R ≃ₐ[Ω] R) * ∏ w ∈ S, Ideal.absNorm w.asIdeal : ℕ) : K)⁻¹} {W | ∃ I, bounded_degree_ideal n d S I ∧ ∃ (x : Fin N → R) (l : Fin N),
      good_point_bounded_degree_ideal_equigenericity (I.map (map (algebraMap K Ω))) x ∧ x l = 1 ∧ W = adjoin K (range x)} (o.prop_fg_over_q K (fg_of_noetherian ⊤)) (finite_singleton _) this ?_ ?_)
    (fun I ⟨g, x, l, h, e⟩ => ⟨_, ⟨I, g, x, l, h, e, rfl⟩, x, l, h, e, rfl⟩) fun W J _ ⟨x, l, h, e, w⟩ => ⟨{J}, fun I _ ⟨x', l', h', e', w'⟩ => ⟨J, Finset.mem_singleton_self J, ?_⟩⟩
  · rintro _ ⟨I, -, x, l, h, e, rfl⟩
    obtain ⟨y, v⟩ := eval_composed_with_w_nonzero h e rfl
    exact ⟨(congrArg FG (arr_2 v.2)).mp (fg_adjoin_of_finite (finite_range y)), holds_commutation_under_algebra_map h e, prod_type_decidable h⟩
  · rintro _ ⟨I, g, x, l, h, e, rfl⟩ _ ⟨I', g', x', l', h', e', rfl⟩ O σ α β t i a u v
    exact sl N n d K Ω R S I I' x x' O σ α β g g' h h' (mem_and_inv_mem_implies_reduction_nonzero O (mul_ne_zero Nat.card_pos.ne' (Finset.prod_ne_zero_iff.2 fun w _ => mt Ideal.absNorm_eq_zero_iff.1 w.ne_bot)) (t _ rfl)) i a
      fun i j => ⟨u _ (div_mem (subset_adjoin K _ ⟨i, rfl⟩) (subset_adjoin K _ ⟨j, rfl⟩)), v _ (div_mem (subset_adjoin K _ ⟨i, rfl⟩) (subset_adjoin K _ ⟨j, rfl⟩))⟩
  obtain ⟨y, v⟩ := eval_composed_with_w_nonzero h e w
  obtain ⟨y', v'⟩ := eval_composed_with_w_nonzero h' e' w'
  have k : ∀ I : Ideal (exponential_map_posdef N K), I.map (map (algebraMap K K)) = I := fun I => (congrArg (Ideal.map · I) (RingHom.ext MvPolynomial.map_id)).trans I.map_id
  exact ⟨W, inferInstance, inferInstance, y', y, (k I).symm ▸ v', (k J).symm ▸ v⟩

theorem main_finiteness_chain : ambient_hypotheses_bundle_ambient_hypotheses_valuation_transfer → good_point_uniqueness_and_base_change → existence_good_point_prime_generates → finiteness_of_family_statement → ring_hom_equality_on_ratios → bounded_degree_ideal_equigenericity.algebraic_elements_in_bottom → bounded_degree_ideal_equigenericity.computable_enumeration_number_fields := by
  intro o _ _ iterated_power_tower_bounded_height_finiteness sl ge N n d K _ _ S
  obtain ⟨T, h⟩ := ge N n d K S
  refine val_compatibility T.finite_toSet h ?_
  rintro J I₀ - ⟨R, _, _, -, z, -, v⟩
  let _ : Algebra K R := ((algebraMap (AlgebraicClosure K) R).comp (algebraMap K _)).toAlgebra
  have : IsScalarTower K (AlgebraicClosure K) R := .of_algebraMap_eq' rfl
  refine (basis_existence_decomposition.mk_word (N := N) (n := n) (d := d) (Ω := AlgebraicClosure K) (R := R) o iterated_power_tower_bounded_height_finiteness sl S).imp fun s u I g ⟨R', _, _, x, z', a, v'⟩ => u I ⟨g, ?_⟩
  obtain ⟨φ⟩ := main_assembly v' v
  obtain ⟨P, p, q, -⟩ := g.1.integral _ (algebraMap K (AlgebraicClosure K))
  obtain ⟨l, m⟩ := not_forall.1 (mt (q 1).2 ((Ideal.ne_top_iff_one P).1 p.ne_top))
  obtain ⟨b, e⟩ := hermitian_norm (l := l) a fun y => m ⟨1, by rw [pow_one, mul_one, a.1 _ 1 (isHomogeneous_X _ l), aeval_X, y]⟩
  exact ⟨_, l, sqrt_eight_lambda_eta φ b e⟩
end ideal_saturation_main_theorems.B
