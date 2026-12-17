import Proofs.gauge_data_framework
import Proofs.alg_iso_from_kernel_agreement
import Proofs.denominator_clearing_transfer
import Proofs.height_one_spectrum_bounds
set_option autoImplicit false

namespace ideal_saturation_main_theorems.C
open MvPolynomial NumberField IsDedekindDomain Module derivation_frame_existence ideal_saturation_main_theorems.B ideal_saturation_main_theorems.bounded_degree_ideal_equigenericity height_one_spectrum_bound
open IntermediateField hiding map

theorem height_one_spectrum_bound.floor_div_unique {Ω R R' : Type} [Field Ω] [Field R] [Field R'] [Algebra Ω R] [Algebra Ω R'] {N : ℕ} {P : Ideal (exponential_map_posdef N Ω)} {x : Fin N → R} {x' : Fin N → R'}
    (h : good_point_bounded_degree_ideal_equigenericity P x) (h' : good_point_bounded_degree_ideal_equigenericity P x') : Nonempty (R ≃ₐ[Ω] R') := by
  have e : ∀ f m, IsHomogeneous f m → (aeval x f = 0 ↔ aeval x' f = 0) := fun f m q => (h.1 f m q).symm.trans (h'.1 f m q)
  have z : ∀ l, x l = 0 ↔ x' l = 0 := fun l => by simpa using e (X l) 1 (isHomogeneous_X _ _)
  by_cases n : ∃ l, x l ≠ 0
  · obtain ⟨l, n⟩ := n
    have n' := mt (z l).2 n
    refine factorization_of_derivative.main_assembly (factorization_of_derivative.hermitian_norm n h.2) (factorization_of_derivative.hermitian_norm n' h'.2) fun f => ?_
    obtain ⟨g, p, q⟩ := factorization_of_derivative.exists_homogeneous_representative l f
    exact (q R x n).symm.trans ((e g _ p).trans (q R' x' n'))
  · have k : ∀ l, x l = 0 := fun l => by_contra fun r => n ⟨l, r⟩
    refine factorization_of_derivative.main_assembly (y := (0 : Fin N → R)) (y₂ := (0 : Fin N → R')) (top_unique (h.2.ge.trans (adjoin.mono _ _ _ fun w ⟨i, j, a⟩ => ⟨i, by simp [a, k]⟩)))
      (top_unique (h'.2.ge.trans (adjoin.mono _ _ _ fun w ⟨i, j, a⟩ => ⟨i, by simp [a, (z i).1 (k i)]⟩))) fun f => by simp

theorem main_implication_chain_for_effective_nullstellensatz : structure_gauge_data → ideal_height_bound_via_spectrum → finite_ideal_covering → bounded_automorphism_count → finite_intermediate_field_bound → intermediate_field_family_bound → global_computable_selection_property.reduction_axioms := by
  intro o ⟨c₁, p₁, h₁⟩ ⟨c₂, p₂, h₂⟩ ⟨c₃, p₃, h₃⟩ ⟨c₄, p₄, h₄⟩ iterated_power_tower_bounded_height_finiteness
  have ad := fun f g a b => ((o.closure_under_arithmetic_2 f g).2 a b).1
  have term_mul := fun f g a b => ((o.closure_under_arithmetic_2 f g).2 a b).2.1
  refine ⟨fun σ => c₁ σ + (c₂ σ + (c₄ (σ + c₃ σ) * (2 * c₃ σ + 1) + c₃ σ * c₃ σ)), ad _ _ p₁ (ad _ _ p₂ (ad _ _ (term_mul _ _ (p₄.comp (ad _ _ .id p₃))
    (ad _ _ (term_mul _ _ (.const 2) p₃) (.const 1))) (term_mul _ _ p₃ p₃))), ?_⟩
  rintro N n d K _ _ S _ rfl
  obtain ⟨var_index_eq, nat_index_eq, pair_two_eq_add⟩ := ite_2 S
  generalize hσ : N + d + finrank ℚ K = σ
  refine ⟨fun I g => ?_, ?_⟩
  · obtain ⟨L, R, _, _, _, _, _, x, t, χ, a1, a2, a3, a_le_t_minus_invR_times_J_with_Q, iterated_double_bound_ackermann_five, iterate_ack_four_le_ack_six, a7⟩ := h₁ σ N n d K S hσ.le I g
    exact ⟨L, R, _, ‹_›, _, _, _, x, t, χ, a1.trans le_self_add, a2, a3, a_le_t_minus_invR_times_J_with_Q, iterated_double_bound_ackermann_five, iterate_ack_four_le_ack_six.trans le_self_add,
      fun α => (a7 α).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 le_self_add) (zero_le_one.trans nat_index_eq))⟩
  obtain ⟨T, t1, t2⟩ := h₂ σ N n d K S hσ.le
  refine (fiber_card (s := equigeneric_ideals K) (Real.exp_pos ((c₄ (σ + c₃ σ) * (2 * c₃ σ + 1) + c₃ σ * c₃ σ : ℕ) * computable_ideal_enumeration.computable_cond S)).le t2 fun J capped_dyadic_ratio => ?_).imp fun U u =>
    ⟨u.1.trans ((mul_le_mul_of_nonneg_right t1 (Real.exp_pos _).le).trans ?_), u.2⟩
  swap
  · rw [← Real.exp_add, ← add_mul, ← Nat.cast_add]
    exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (Nat.cast_le.2 le_add_self) (zero_le_one.trans nat_index_eq))
  by_cases ex : ∃ I, equigeneric_ideals (AlgebraicClosure K) I J
  swap
  · exact ⟨∅, by simpa using (Real.exp_pos _).le, fun I _ b => (ex ⟨I, b⟩).elim⟩
  obtain ⟨-, R, _, _, -, z, -, hz⟩ := ex
  letI := ((algebraMap (AlgebraicClosure K) R).comp (algebraMap K _)).toAlgebra
  have : IsScalarTower K (AlgebraicClosure K) R := .of_algebraMap_eq fun _ => rfl
  have a1 := h₃ σ N n d K S hσ.le J R z capped_dyadic_ratio hz
  have : Finite (R ≃ₐ[AlgebraicClosure K] R) := ENat.card_lt_top.1 (a1.trans_lt (ENat.coe_lt_top _))
  have a2 : Nat.card (R ≃ₐ[AlgebraicClosure K] R) ≤ c₃ σ := by rw [ENat.card_eq_coe_natCard] at a1; exact_mod_cast a1
  have m0 := Nat.mul_pos (Nat.card_pos (α := R ≃ₐ[AlgebraicClosure K] R)) var_index_eq
  obtain ⟨𝓛, l1, sum_type_cardinality_bound⟩ := h₄ (σ + c₃ σ) K (AlgebraicClosure K) _ (by omega) m0
  have eval_composed_with_w_nonzero : ∀ {I : Ideal (exponential_map_posdef N K)} {x : Fin N → R} {W : IntermediateField K R}, good_point_bounded_degree_ideal_equigenericity (I.map (map (algebraMap K (AlgebraicClosure K)))) x →
      W = adjoin K {w | ∃ i j, w = x i / x j} → ∃ y : Fin N → W, good_point_bounded_degree_ideal_equigenericity (I.map (map (algebraMap K K))) y :=
    fun h w => alg_indep_elim h (o.field N K _ _).1 (fun f m q c => factorization_of_derivative.gl_one_section_exists q c _) w
  obtain ⟨U, u1, primrec_snd_unpair⟩ := matrix_selector (p := fun (I : Ideal (exponential_map_posdef N K)) (W : IntermediateField K R) => bounded_degree_ideal n d S I ∧ ∃ x : Fin N → R,
      good_point_bounded_degree_ideal_equigenericity (I.map (map (algebraMap K (AlgebraicClosure K)))) x ∧ W = adjoin K {w | ∃ i j, w = x i / x j})
    (iterated_power_tower_bounded_height_finiteness K (AlgebraicClosure K) R _ _ (c₃ σ) 𝓛 (fun L r => sum_type_cardinality_bound L (r.trans (Nat.cast_le.2 le_add_self))) a1
      (fun W ⟨I, _, x, h, w⟩ => ⟨(eval_composed_with_w_nonzero h w).elim fun y q => factorization_of_derivative.FG_preserved_under_equiv q.2, fun a q => by
          obtain ⟨b, r⟩ := holds_commutation_under_algebra_map h (q.algHom W.val) (residue_ring_homomorphism.lift_fraction_ring (w.le a.2))
          exact mem_bot.2 ⟨b, Subtype.ext r⟩, top_unique (h.2.ge.trans (adjoin.mono _ _ _ fun r m => w.ge (subset_adjoin _ _ m)))⟩)
      fun W ⟨I, g, x, h, w⟩ W' ⟨I', g', x', h', w'⟩ O τ α β q i c a b => o.ring_hom_eq_ratios N n d K _ R S I I' x x' O τ α β g g' h h' (by
          have r := (O.valuation_le_one_iff _).2 (q _ rfl)
          rw [map_inv₀, map_natCast, map_inv₀] at r
          exact le_antisymm ((O.valuation_le_one_iff _).2 (natCast_mem O _)) ((inv_le_one₀ (O.valuation.pos_iff.2 (Nat.cast_ne_zero.2 m0.ne'))).1 r)) i c
        fun i j => ⟨a _ (w.ge (subset_adjoin _ _ ⟨i, j, rfl⟩)), b _ (w'.ge (subset_adjoin _ _ ⟨i, j, rfl⟩))⟩)
  refine ⟨U, le_of_le_default (abs_nonneg _) nat_index_eq pair_two_eq_add a2 l1 u1, fun I g ⟨R', _, _, x, x', h, h'⟩ => ?_⟩
  obtain ⟨e⟩ := height_one_spectrum_bound.floor_div_unique h' hz
  obtain ⟨I', m, -, y, q, w⟩ := primrec_snd_unpair I _ ⟨g, _, sigma_fst_is_type_fn e h, rfl⟩
  obtain ⟨s, s1⟩ := eval_composed_with_w_nonzero (sigma_fst_is_type_fn e h) rfl
  obtain ⟨s', s2⟩ := eval_composed_with_w_nonzero q w
  exact ⟨I', m, _, _, _, s, s', s1, s2⟩

end ideal_saturation_main_theorems.C
