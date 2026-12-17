import Proofs.modular_polarization_data
import Proofs.polynomial_root_bounds
import Proofs.abelian_variety_torsion
import Proofs.discriminant_log_bounds_2
import Proofs.height_embedding_bounds

namespace matrix_quadratic_forms_2

open galois_stabilizer_spec NumberField Module Height discriminant_bound_number_field
open scoped IntermediateField

def double_factorial_times_n (n : ℕ) : ℕ := (2 ^ n).factorial * n

def tower_height_bound_matrix_quadratic_forms (n : ℕ) : ℕ := double_factorial_times_n n + (n.factorial ^ ((double_factorial_times_n n ^ double_factorial_times_n n + 1) *
  (2 * (double_factorial_times_n n ^ double_factorial_times_n n) ^ 2)) * 2 ^ double_factorial_times_n n + 2) ^ double_factorial_times_n n

variable {n : ℕ} {K : field_structure_def} [NumberField K] {G : Type} [Monoid G] [Fintype G] {ρ : stabilizer_of_intermediate_field K →* G}

theorem number_field_existence_bounded_degree (hK : finrank ℚ K ≤ n) (hG : Fintype.card G ≤ n)
    (h : ∃ Z : Finset algebraic_closure_Q_galois_stabilizer_arithmetic, ∀ s : stabilizer_of_intermediate_field K, (∀ z ∈ Z, s.1 z = z) → ρ s = 1) :
    ∃ (L : field_structure_def) (_ : NumberField L), finrank ℚ L ≤ double_factorial_times_n n ∧ ∀ s : stabilizer_of_intermediate_field K, (∀ z ∈ L, s.1 z = z) ↔ ρ s = 1 := by
  classical
  let w : stabilizer_of_intermediate_field K →* AddMonoid.End (G → ZMod 2) :=
    { toFun := fun s => (LinearMap.funLeft ℤ (ZMod 2) (· * ρ s)).toAddMonoidHom
      map_one' := AddMonoidHom.ext fun y => funext fun x => congrArg y (by simp)
      map_mul' := fun s t => AddMonoidHom.ext fun y => funext fun x => congrArg y (by simp [mul_assoc]) }
  have one (s : stabilizer_of_intermediate_field K) (e : ρ s = 1) (y : G → ZMod 2) : w s y = y :=
    funext fun x => congrArg y (by simp [e])
  obtain ⟨Z, morphism_evaluation_at_points⟩ := h
  obtain ⟨L, _, -, d, k⟩ := torsion_extension_criterion (K := K) w (N := 0) (c := 2 ^ n) (Set.toFinite _)
    ((Set.ncard_le_card _).trans (by
      rw [Nat.card_eq_fintype_card, Fintype.card_fun, ZMod.card]
      exact Nat.pow_le_pow_right two_pos hG)) ⟨Z, fun s e y _ => one s (morphism_evaluation_at_points s e) y⟩
  refine ⟨L, inferInstance, d.trans (Nat.mul_le_mul_left _ hK), fun s => (k s).trans
    ⟨fun e => by_contra fun o => ?_, fun e y _ => one s e y⟩⟩
  have : (Pi.single 1 1 : G → ZMod 2) (1 * ρ s) = (Pi.single 1 1 : G → ZMod 2) 1 :=
    congrFun (e (Pi.single 1 1) (zero_smul _ _)) 1
  rw [one_mul, Pi.single_eq_of_ne o, Pi.single_eq_same] at this
  exact zero_ne_one this

theorem number_field_existence_bounded_height (hK : finrank ℚ K ≤ n ∧ (discr K).natAbs ≤ n) (hG : Fintype.card G ≤ n)
    (h : ∃ Z : Finset algebraic_closure_Q_galois_stabilizer_arithmetic, ∀ s : stabilizer_of_intermediate_field K, (∀ z ∈ Z, s.1 z = z) → ρ s = 1)
    (u : ∀ (w : rule_entry K) (E : padic_data w) (s : stabilizer_of_intermediate_field K), n < E.p → p_adic_power_condition E.e 1 s.1 → ρ s = 1) :
    ∃ (L : field_structure_def) (_ : NumberField L) (a : L), finrank ℚ L ≤ tower_height_bound_matrix_quadratic_forms n ∧ mulHeight₁ a ≤ tower_height_bound_matrix_quadratic_forms n ∧
      ∀ s t : stabilizer_of_intermediate_field K, s.1 a = t.1 a → ρ s = ρ t := by
  obtain ⟨L, _, d, k⟩ := number_field_existence_bounded_degree hK.1 hG h
  have D := discriminant_radical_bound_number_field_discriminant_bounds_3 d n.factorial_ne_zero fun p hp m => hp.dvd_factorial.2 (not_lt.1 fun l => by
    have := Fact.mk hp
    refine unramified_prime_preserved_under_extension (K := K) (fun o => ?_) (fun w hw g ⟨E, e⟩ => (k g).2 (u w E g ?_ e)) m
    · exact (l.trans_le ((Nat.le_of_dvd (Int.natAbs_pos.2 (discr_ne_zero K)) o).trans hK.2)).false
    · have := (E.above _).1 hw
      rw [Int.cast_natCast, show (((p : 𝓞 K) : K) : algebraic_closure_Q_galois_stabilizer_arithmetic) = p by simp, map_natCast, galois_stabilizer_arithmetic.padic_norm_roots_of_unity.norm_nat_lt_one_iff_dvd] at this
      rwa [(Nat.prime_dvd_prime_iff_eq E.prime.out hp).1 this])
  obtain ⟨a, i, g, c⟩ := number_field_discriminant_height_bounds.nat_computable_arithmetic.dependent_pair_implies_algebraic_element d D
  refine ⟨L, inferInstance, a, d.trans (Nat.le_add_right _ _),
    (number_field_discriminant_height_bounds.mul_height_bound_by_embedding_bound i (by exact_mod_cast Nat.succ_pos _) c).trans ?_, fun s t e => ?_⟩
  · exact_mod_cast (Nat.pow_le_pow_right (Nat.succ_pos _) d).trans (Nat.le_add_left _ _)
  have : ((t⁻¹ * s).1.toRingHom.comp (algebraMap L algebraic_closure_Q_galois_stabilizer_arithmetic)).toRatAlgHom = (algebraMap L algebraic_closure_Q_galois_stabilizer_arithmetic).toRatAlgHom := by
    refine AlgHom.ext_of_adjoin_eq_top (s := {a}) ?_ ?_
    · rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic (Algebra.IsAlgebraic.isAlgebraic a), g]
      rfl
    · rintro _ rfl
      exact (t.1.symm_apply_eq).2 e
  rw [← mul_inv_cancel_left t s, map_mul, (k (t⁻¹ * s)).1 fun z m => DFunLike.congr_fun this ⟨z, m⟩, mul_one]

theorem finite_bound_galois_representations : bounded_character_group_finiteness := by
  classical
  obtain ⟨W, hW, e⟩ : ∃ W : ℕ → ℕ, Computable W ∧ ∀ H, W H =
      ((bounded_integer_lists_iterated ((H * H) ^ H * 2 ^ H * H ^ H) (H + 1)).map List.length).sum :=
    ⟨_, galois_stabilizer_arithmetic.prime_ideal_containment_set.computable_nat_list_sum (galois_stabilizer_arithmetic.prime_ideal_containment_set.map computability_bounded_lists_params (galois_stabilizer_arithmetic.prime_ideal_containment_set.computable_list_length_computable_function_closure_5 .snd)), fun _ => rfl⟩
  have hD : Computable double_factorial_times_n := by
    unfold double_factorial_times_n
    fun_prop
  have hH : Computable tower_height_bound_matrix_quadratic_forms := by
    unfold tower_height_bound_matrix_quadratic_forms
    fun_prop
  refine ⟨fun n => W (tower_height_bound_matrix_quadratic_forms n) * n ^ W (tower_height_bound_matrix_quadratic_forms n), by fun_prop, fun n K _ G _ _ hK hG => ?_⟩
  obtain ⟨Z, c, m⟩ := roots_bounded_by_polynomial_list (bounded_integer_lists_iterated ((tower_height_bound_matrix_quadratic_forms n * tower_height_bound_matrix_quadratic_forms n) ^ tower_height_bound_matrix_quadratic_forms n *
    2 ^ tower_height_bound_matrix_quadratic_forms n * tower_height_bound_matrix_quadratic_forms n ^ tower_height_bound_matrix_quadratic_forms n) (tower_height_bound_matrix_quadratic_forms n + 1))
  rw [← e] at c
  let ι : algebraic_closure_Q_galois_stabilizer_arithmetic →+* ℂ := (IsAlgClosed.lift : algebraic_closure_Q_galois_stabilizer_arithmetic →ₐ[ℚ] ℂ)
  let P (x : ℂ × (Z → G)) (ρ : stabilizer_of_intermediate_field K →* G) : Prop :=
    ∃ a, ι a = x.1 ∧ ∀ s : stabilizer_of_intermediate_field K, ∃ z : Z, ι (s.1 a) = z ∧ ρ s = x.2 z
  refine ⟨(Z ×ˢ Finset.univ).image fun x => if h : ∃ ρ, P x ρ then h.choose else 1,
    Finset.card_image_le.trans ?_, fun ρ h u => ?_⟩
  · rw [Finset.card_product, Finset.card_univ, Fintype.card_fun, Fintype.card_coe]
    exact Nat.mul_le_mul c ((Nat.pow_le_pow_left hG _).trans (Nat.pow_le_pow_right (finrank_pos.trans_le hK.1) c))
  obtain ⟨L, _, a, d, l, k⟩ := number_field_existence_bounded_height hK hG h u
  have mem (s : stabilizer_of_intermediate_field K) : ι (s.1 a) ∈ Z := by
    obtain ⟨q, p, o, r⟩ := integer_relation_from_height_bound (ι.comp (s.1.toRingHom.comp (algebraMap L algebraic_closure_Q_galois_stabilizer_arithmetic))) d l
    exact m _ q p o r
  have p : P (ι a, fun z => if h : ∃ s : stabilizer_of_intermediate_field K, ι (s.1 a) = z then ρ h.choose else 1) ρ :=
    ⟨a, rfl, fun s => ⟨⟨_, mem s⟩, rfl, by
      have h : ∃ t : stabilizer_of_intermediate_field K, ι (t.1 a) = ι (s.1 a) := ⟨s, rfl⟩
      dsimp only
      rw [dite_eq_left h]
      exact k _ _ (ι.injective h.choose_spec).symm⟩⟩
  refine Finset.mem_image.2 ⟨_, Finset.mem_product.2 ⟨mem 1, Finset.mem_univ _⟩,
    (dite_eq_left ⟨ρ, p⟩).trans (MonoidHom.ext fun s => ?_)⟩
  obtain ⟨b, hb, q⟩ := (⟨ρ, p⟩ : ∃ ρ, P _ ρ).choose_spec
  obtain ⟨b', hb', q'⟩ := p
  obtain ⟨z, z₁, z₂⟩ := q s
  obtain ⟨z', z₃, h_sl2_point⟩ := q' s
  rw [z₂, h_sl2_point, Subtype.ext (z₁.symm.trans ((ι.injective (hb.trans hb'.symm) ▸ rfl : ι (s.1 b) = ι (s.1 b')).trans z₃))]

end matrix_quadratic_forms_2
