import Proofs.specialization_height_bounds_2
import Proofs.nat_power_inequalities
import Proofs.effective_nullstellensatz_10
set_option autoImplicit false

noncomputable section

open MvPolynomial NumberField IsDedekindDomain Module derivation_frame_existence ideal_saturation_main_theorems.B ideal_saturation_main_theorems.bounded_degree_ideal_equigenericity ideal_saturation_main_theorems.C ideal_saturation_main_theorems.C.height_one_spectrum_bound
open IntermediateField hiding map

namespace ideal_saturation_main_theorems.L

theorem main_implication_chain_for_ideal_bounds : structure_gauge_data → finite_set_of_ideals_over_algebraic_closure → automorphism_cardinality_bound → finite_intermediate_fields_bound_specialization_height_bounds → intermediate_field_family_bound → finite_set_of_ideals_over_base_field := by
  intro o ⟨c₂, p₂, h₂⟩ ⟨c₃, p₃, h₃⟩ ⟨c₄, p₄, h₄⟩ iterated_power_tower_bounded_height_finiteness
  have ad := fun f g a b => ((o.closure_under_arithmetic_2 f g).2 a b).1
  have term_mul := fun f g a b => ((o.closure_under_arithmetic_2 f g).2 a b).2.1
  refine ⟨fun σ => c₂ σ + (c₄ (c₃ σ) + (2 * c₃ σ + 1) + c₃ σ * c₃ σ + 1) + 1, ad _ _ (ad _ _ p₂ (ad _ _ (ad _ _ (ad _ _
    (p₄.comp p₃) (ad _ _ (term_mul _ _ (.const 2) p₃) (.const 1))) (term_mul _ _ p₃ p₃)) (.const 1))) (.const 1), ?_⟩
  intro σ N n d K _ _ S hσ
  beta_reduce
  obtain ⟨var_index_eq, nat_index_eq, pair_two_eq_add⟩ := ite_2 S
  have r2 : 2 ≤ 2 * finrank ℚ K := Nat.le_mul_of_pos_right 2 finrank_pos
  obtain ⟨T, t1, t2⟩ := h₂ σ N n d K S hσ
  refine (fiber_card (s := equigeneric_ideals K) (Real.exp_pos (((2 * finrank ℚ K) ^ c₄ (c₃ σ) * (2 * c₃ σ + 1) + c₃ σ * c₃ σ : ℕ) *
    computable_ideal_enumeration.computable_cond S)).le t2 fun J capped_dyadic_ratio => ?_).imp fun U u =>
      ⟨u.1.trans ((mul_le_mul_of_nonneg_right t1 (Real.exp_pos _).le).trans ?_), u.2⟩
  swap
  · rw [← Real.exp_add, ← add_mul]
    refine Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right ?_ (zero_le_one.trans nat_index_eq))
    exact_mod_cast poly_p.ad r2 le_rfl (poly_p.ad r2 (poly_p.sigma_fst_U le_rfl (poly_p.cons_bit r2 _)) (poly_p.cons_bit r2 _))
  by_cases ex : ∃ I, equigeneric_ideals (AlgebraicClosure K) I J
  swap
  · exact ⟨∅, by simpa using (Real.exp_pos _).le, fun I _ b => (ex ⟨I, b⟩).elim⟩
  obtain ⟨-, R, _, _, -, z, -, hz⟩ := ex
  letI := ((algebraMap (AlgebraicClosure K) R).comp (algebraMap K _)).toAlgebra
  have : IsScalarTower K (AlgebraicClosure K) R := .of_algebraMap_eq fun _ => rfl
  have a1 := h₃ σ N n d K S hσ J R z capped_dyadic_ratio hz
  have : Finite (R ≃ₐ[AlgebraicClosure K] R) := ENat.card_lt_top.1 (a1.trans_lt (ENat.coe_lt_top _))
  have a2 : Nat.card (R ≃ₐ[AlgebraicClosure K] R) ≤ c₃ σ := by rw [ENat.card_eq_coe_natCard] at a1; exact_mod_cast a1
  have m0 := Nat.mul_pos (Nat.card_pos (α := R ≃ₐ[AlgebraicClosure K] R)) var_index_eq
  obtain ⟨𝓛, l1, sum_type_cardinality_bound⟩ := h₄ (c₃ σ) K (AlgebraicClosure K) _ m0
  have eval_composed_with_w_nonzero : ∀ {I : Ideal (exponential_map_posdef N K)} {x : Fin N → R} {W : IntermediateField K R}, good_point_bounded_degree_ideal_equigenericity (I.map (map (algebraMap K (AlgebraicClosure K)))) x →
      W = adjoin K {w | ∃ i j, w = x i / x j} → ∃ y : Fin N → W, good_point_bounded_degree_ideal_equigenericity (I.map (map (algebraMap K K))) y :=
    fun h w => alg_indep_elim h (o.field N K _ _).1 (fun f m q c => factorization_of_derivative.gl_one_section_exists q c _) w
  obtain ⟨U, u1, primrec_snd_unpair⟩ := matrix_selector (p := fun (I : Ideal (exponential_map_posdef N K)) (W : IntermediateField K R) => bounded_degree_ideal n d S I ∧ ∃ x : Fin N → R,
      good_point_bounded_degree_ideal_equigenericity (I.map (map (algebraMap K (AlgebraicClosure K)))) x ∧ W = adjoin K {w | ∃ i j, w = x i / x j})
    (iterated_power_tower_bounded_height_finiteness K (AlgebraicClosure K) R _ _ (c₃ σ) 𝓛 sum_type_cardinality_bound a1
      (fun W ⟨I, _, x, h, w⟩ => ⟨(eval_composed_with_w_nonzero h w).elim fun y q => factorization_of_derivative.FG_preserved_under_equiv q.2, fun a q => by
          obtain ⟨b, r⟩ := holds_commutation_under_algebra_map h (q.algHom W.val) (C.residue_ring_homomorphism.lift_fraction_ring (w.le a.2))
          exact mem_bot.2 ⟨b, Subtype.ext r⟩, top_unique (h.2.ge.trans (adjoin.mono _ _ _ fun r m => w.ge (subset_adjoin _ _ m)))⟩)
      fun W ⟨I, g, x, h, w⟩ W' ⟨I', g', x', h', w'⟩ O τ α β q i c a b => o.ring_hom_eq_ratios N n d K _ R S I I' x x' O τ α β g g' h h' (by
          have r := (O.valuation_le_one_iff _).2 (q _ rfl)
          rw [map_inv₀, map_natCast, map_inv₀] at r
          exact le_antisymm ((O.valuation_le_one_iff _).2 (natCast_mem O _)) ((inv_le_one₀ (O.valuation.pos_iff.2 (Nat.cast_ne_zero.2 m0.ne'))).1 r)) i c
        fun i j => ⟨a _ (w.ge (subset_adjoin _ _ ⟨i, j, rfl⟩)), b _ (w'.ge (subset_adjoin _ _ ⟨i, j, rfl⟩))⟩)
  refine ⟨U, le_of_le_default (abs_nonneg _) nat_index_eq pair_two_eq_add a2 l1 u1, fun I g ⟨R', _, _, x, x', h, h'⟩ => ?_⟩
  obtain ⟨e⟩ := C.height_one_spectrum_bound.floor_div_unique h' hz
  obtain ⟨I', m, -, y, q, w⟩ := primrec_snd_unpair I _ ⟨g, _, sigma_fst_is_type_fn e h, rfl⟩
  obtain ⟨s, s1⟩ := eval_composed_with_w_nonzero (sigma_fst_is_type_fn e h) rfl
  obtain ⟨s', s2⟩ := eval_composed_with_w_nonzero q w
  exact ⟨I', m, _, _, _, s, s', s1, s2⟩

end ideal_saturation_main_theorems.L
