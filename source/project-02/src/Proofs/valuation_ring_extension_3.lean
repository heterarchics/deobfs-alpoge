import Proofs.valuation_localization_ideal
import Proofs.valuation_ring_axiom_levels

noncomputable section
namespace bounded_height_framework.filter_structure_shift_lift_convexity.bivariate_polynomial_evaluation
open valuation_derivation_degree.V IsLocalRing Polynomial IntermediateField Module
open scoped Classical Polynomial.Bivariate

variable {K L : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field L] [Algebra K L] [transcendence_cone_data K L] {m : ℕ}
  {Q : Fin m → place_type_measure_minkowski_constructions K L} {R : Subring K} {c : reduction_problem_data K L m}

omit [IsAlgClosed K] [CharZero K] [transcendence_cone_data K L] in
theorem ring_b_le_R {S : Subring L} (hc : ∀ a ∈ R, algebraMap K L a ∈ S) (hφ : c.φ ∈ S) (hz : c.z ∈ S)
    (hh : (c.val c.h)⁻¹ ∈ S) : c.ring R ≤ S := gen_le_iff.2 ⟨hc, by rintro _ (rfl | rfl | rfl) <;> assumption⟩

omit [IsAlgClosed K] [CharZero K] [transcendence_cone_data K L] in
theorem ring_generated_membership : c.φ ∈ c.ring R ∧ c.z ∈ c.ring R ∧ (c.val c.h)⁻¹ ∈ c.ring R :=
  ⟨mem_gen_of_mem_set (by simp), mem_gen_of_mem_set (by simp), mem_gen_of_mem_set (by simp)⟩

theorem polynomial_representation_of_ring_element (h : integral_basis_base_change_valuation_ring_axioms_2) (g : c.good_function_structure_probabilistic_independence_bounds R Q) {y : L} (hy : y ∈ c.ring R) :
    ∃ (n : ℕ) (p : K[X][Y]), (∀ i j, (p.coeff i).coeff j ∈ R) ∧ c.val p = c.val c.h ^ n * y := by
  obtain ⟨-, -, h₁, h₂, -⟩ := h K L m Q R c g
  obtain ⟨n, hn⟩ := (h₂ y).1 hy
  obtain ⟨p, -, hp⟩ := (h₁ _).1 hn
  exact ⟨n, p, hp⟩

omit [CharZero K] in
theorem exists_valuation_strict_on_ideal (A : Subring L) (hc : ∀ a, algebraMap K L a ∈ A) (I : Ideal A) (h0 : I ≠ ⊥) (h1 : I ≠ ⊤) :
    ∃ P : place_type_measure_minkowski_constructions K L, (∀ f ∈ A, P.1 f ≤ 1) ∧ ∀ f ∈ I, P.1 (f : L) < 1 :=
  ideal_gives_place ⟨A.toSubsemiring, hc⟩ I h0 h1

theorem valuation_extension_property_bivariate_polynomial_evaluation (h : condition_level_5_valuation_ring_axioms) (g : c.good_function_structure_probabilistic_independence_bounds ⊤ Q) (le : integral_closure_gen_valuation_ring_axioms (⊤ : Subring K) c.φ ≤ c.ring ⊤) :
    c.coprime_condition ⊤ := by
  by_contra n
  have hc : ∀ a, algebraMap K L a ∈ c.ring ⊤ := fun a => algebra_map_mem_gen trivial
  have mem : ∀ p, c.val p ∈ c.ring ⊤ := fun p =>
    val_poly_in_subring (R := ⊤) (fun a _ => hc a) ring_generated_membership.1 ring_generated_membership.2.1 fun _ _ => trivial
  obtain ⟨h₁, h₂, -⟩ := h.linear_vars_excluding K L m Q ⊤ c g
  obtain ⟨P, hP, hI⟩ := exists_valuation_strict_on_ideal (c.ring ⊤) hc (Ideal.span {⟨_, mem (derivative_monomial_map c.G)⟩, ⟨_, mem (derivative c.G)⟩})
    (fun e => h₂ (congrArg Subtype.val (Ideal.span_eq_bot.1 e ⟨_, mem (derivative c.G)⟩ (by simp)))) fun e => by
      obtain ⟨a, b, e⟩ := Ideal.mem_span_pair.1 ((Ideal.eq_top_iff_one _).1 e)
      exact n ⟨a, a.2, b, b.2, congrArg Subtype.val e⟩
  have hφ := hP _ ring_generated_membership.1
  refine valuation_irreducible_poly_contradiction P hφ (hP _ ring_generated_membership.2.1) g.tr h₁ (fun y hy => ?_)
    (hI ⟨_, mem _⟩ (Ideal.subset_span (by simp))) (hI ⟨_, mem _⟩ (Ideal.subset_span (by simp)))
  obtain ⟨w, e, hw⟩ := valuation_closure_element g.tr P hφ hy
  have cl := (h.closure K L ⊤ (fun _ => trivial) c.φ g.tr).2.2.2.1
  obtain ⟨n, q, -, hq⟩ := polynomial_representation_of_ring_element h.linear_vars_excluding g (le ((cl w).2 fun P l => (hw P l).1))
  obtain ⟨n', p, -, hp⟩ := polynomial_representation_of_ring_element h.linear_vars_excluding g (le ((cl _).2 fun P l => (hw P l).2))
  have u : P.1 (c.val c.h) = 1 := le_antisymm (hP _ (mem _)) (by
    have := hP _ ring_generated_membership.2.2
    rwa [map_inv₀, inv_le_one₀ ((Valuation.pos_iff _).2 g.ne)] at this)
  unfold reduction_problem_data.val at *
  exact ⟨c.h ^ n * p, c.h ^ n' * q, by simp only [map_mul, map_pow, hq, u, e, one_pow, mul_one],
    by simp only [map_mul, map_pow, hq, hp]; ring⟩

variable {W : ValuationSubring K} (V : lifted_valuation L W)

omit [IsAlgClosed K] [CharZero K] [transcendence_cone_data K L] in
def residue_map_restriction {S : Subring L} (h : S ≤ V.V.toSubring) : S →+* V.residue_field_of_lift :=
  (residue V.V).comp (S.subtype.codRestrict V.V fun a => h a.2)

omit [IsAlgClosed K] [CharZero K] [transcendence_cone_data K L] in
theorem residue_map_restriction_evaluation {S : Subring L} (h : S ≤ V.V.toSubring) (a : S) : residue_map_restriction V h a = V.subgroup_map a :=
  (V.extend_valuation_mem (h a.2)).symm

theorem valuation_unit_iff_not_less_than_one {F : Type} [Field F] (U : ValuationSubring F) {x : F} (h : x ∈ U) :
    U.valuation x = 1 ↔ ¬ U.valuation x < 1 := by rw [not_lt, ((U.valuation_le_one_iff x).2 h).ge_iff_eq]

theorem unit_valuation_implies_inverse_in_subring_bivariate_polynomial_evaluation {F : Type} [Field F] (U : ValuationSubring F) {x : F} (h : U.valuation x = 1) : x⁻¹ ∈ U :=
  (U.valuation_le_one_iff _).1 (by simp [h])

theorem normal_form (h : condition_level_5_valuation_ring_axioms) (hW : ∀ q : ℚ, (q : K) ∈ W) {φ : L} (hV : V ∈ relevant_valuations_set W φ)
    (cs : Finset (reduction_problem_data K L m)) (hc : ∀ c ∈ cs, c.φ = φ ∧ c.good_function_structure_probabilistic_independence_bounds W.toSubring Q ∧ c.z ∈ integral_closure_gen_valuation_ring_axioms W.toSubring φ ∧
      integral_closure_gen_valuation_ring_axioms W.toSubring φ ≤ c.ring W.toSubring ∧ c.coprime_condition W.toSubring) (β : reduction_problem_data K L m → L)
    (hβ : ∀ c, β c ∈ integral_closure_gen_valuation_ring_axioms W.toSubring φ) (sum : ∑ c ∈ cs, β c * c.val c.h = 1) {y : V.residue_field_of_lift}
    (hy : y ∈ integral_closure_gen_valuation_ring_axioms (⊤ : Subring (ResidueField W)) (V.subgroup_map φ)) : ∃ y' ∈ integral_closure_gen_valuation_ring_axioms W.toSubring φ, V.subgroup_map y' = y := by
  obtain ⟨_, _, hb, hb', -⟩ := h.basic K L W hW
  obtain ⟨_, -, mv, tr⟩ := hb V
  have le : integral_closure_gen_valuation_ring_axioms W.toSubring φ ≤ V.V.toSubring := adic_subring_le_valuation_ring (fun a ha => (V.above a).2 ha) hV.1
  set A := (residue_map_restriction V le).range
  have A_j_le_F : ∀ a, a ∈ A ↔ ∃ y' ∈ integral_closure_gen_valuation_ring_axioms W.toSubring φ, V.subgroup_map y' = a := fun a =>
    ⟨fun ⟨b, e⟩ => ⟨b, b.2, by rw [← e, residue_map_restriction_evaluation]⟩, fun ⟨b, m, e⟩ => ⟨⟨b, m⟩, by rw [← e, residue_map_restriction_evaluation]⟩⟩
  have valuation_module : ∀ {a}, a ∈ integral_closure_gen_valuation_ring_axioms W.toSubring φ → V.subgroup_map a ∈ A := fun m => (A_j_le_F _).2 ⟨_, m, rfl⟩
  have tower_height_base : ∀ a ∈ W.toSubring, algebraMap K L a ∈ integral_closure_gen_valuation_ring_axioms W.toSubring φ := fun a m => gen_le (algebra_map_mem_gen m)
  have h_mem_adj : φ ∈ integral_closure_gen_valuation_ring_axioms W.toSubring φ := gen_le (mem_gen_of_mem_set rfl)
  have combined_param : ∀ a, algebraMap (ResidueField W) V.residue_field_of_lift a ∈ A := fun a => by
    obtain ⟨a, rfl⟩ := residue_surjective a
    exact V.extend_valuation_algebra_map a ▸ valuation_module (tower_height_base a a.2)
  obtain ⟨y, hyV, rfl⟩ := V.residue_map_fin_fun_surjective y
  obtain ⟨s, hs, s1, hsy⟩ := (h.closure K L W hW φ (tr φ hV).1).2.2.2.2.2.2.2.1 V hV y hyV
  have s0 := V.valuation_eq_one_iff_unit_map_nonzero.2 s1
  rw [← A_j_le_F]
  by_contra n
  let I : Ideal A :=
    { carrier := {a | a.1 * V.subgroup_map y ∈ A}
      add_mem' := fun a b => by simpa [add_mul] using add_mem a b
      zero_mem' := by simp
      smul_mem' := fun a b e => by simpa [mul_assoc] using mul_mem a.2 e }
  obtain ⟨P, hP, hI⟩ := exists_valuation_strict_on_ideal A combined_param I (fun e => by
    have : (⟨_, valuation_module hs⟩ : A) ∈ I := show V.subgroup_map s * V.subgroup_map y ∈ A from V.cast_zmod_mul (le hs) hyV ▸ valuation_module hsy
    rw [e] at this
    exact s0 (congrArg Subtype.val this)) fun e => n (by
      have : (1 : A).1 * V.subgroup_map y ∈ A := (Ideal.eq_top_iff_one _).1 e
      simpa using this)
  obtain ⟨index_map_fin2_to_fin7, hU⟩ := hb' ⟨V, P⟩
  set U := tower_solution.ring ⟨V, P⟩
  have h_extended_model : integral_closure_gen_valuation_ring_axioms W.toSubring φ ≤ U.toSubring := fun a m => (hU a).2.1.2 ⟨le m, hP _ (valuation_module m)⟩
  have lt : ∀ a ∈ U, ∀ b, U.valuation b < 1 → U.valuation (a * b) < 1 := fun a m b l => by
    rw [map_mul]; exact (mul_le_of_le_one_left' ((U.valuation_le_one_iff a).2 m)).trans_lt l
  have one : ∀ a ∈ integral_closure_gen_valuation_ring_axioms W.toSubring φ, ¬ U.valuation a < 1 → P.1 (V.subgroup_map a) = 1 := fun a m l =>
    (hP _ (valuation_module m)).eq_of_not_lt fun e => l ((hU a).2.2.2 ⟨le m, e⟩)
  obtain ⟨c, m, hh⟩ : ∃ c ∈ cs, ¬ U.valuation (c.val c.h) < 1 := by
    by_contra! e
    have := U.valuation.map_sum_lt one_ne_zero fun c m => lt _ (h_extended_model (hβ c)) _ (e c m)
    simp [sum] at this
  obtain ⟨rfl, g, choose_good_lift, lc, a, ha, b, hb, smul_2⟩ := hc c m
  have hB : c.val c.h ∈ integral_closure_gen_valuation_ring_axioms W.toSubring c.φ := val_poly_in_subring tower_height_base h_mem_adj choose_good_lift fun i j => (g.coeff i j).2
  have param_bound_2 : c.ring W.toSubring ≤ U.toSubring := ring_b_le_R (fun a m => h_extended_model (tower_height_base a m)) (h_extended_model h_mem_adj) (h_extended_model choose_good_lift)
    (unit_valuation_implies_inverse_in_subring_bivariate_polynomial_evaluation U ((valuation_unit_iff_not_less_than_one U (h_extended_model hB)).2 hh))
  obtain ⟨G, hG⟩ := lift_val_eq_smul_sum c.G fun i j => (g.coeff i j).1
  have flat_energy := fun p => (aevalAeval_residue_commutes V (le h_mem_adj) (le choose_good_lift) p).2
  have q_one_identity_bound : ∀ p : W[X][Y], c.val (p.map (mapRingHom W.subtype)) ∈ integral_closure_gen_valuation_ring_axioms W.toSubring c.φ := fun p =>
    val_poly_in_subring tower_height_base h_mem_adj choose_good_lift fun i j => by simp
  have t' := (mv _).1 hV
  have : V.subgroup_map (s * y) / V.subgroup_map s ∈ regular_span_submodule A P := by
    refine transcendental_valuation_localization_membership P A hP combined_param (valuation_module h_mem_adj) (valuation_module choose_good_lift) t' (G := G.map (mapRingHom (residue W))) ?_ ?_ ?_ (valuation_module hsy) (valuation_module hs) ?_
    · rw [← flat_energy, hG]; exact (congrArg V.subgroup_map g.root).trans V.extend_valuation_zero
    · rw [eq_formalDerivative2, formalDerivative2_map, derivative_map, ← flat_energy, ← flat_energy]
      rw [← hG, eq_formalDerivative2, formalDerivative2_map, derivative_map] at smul_2
      by_contra! e
      have := U.valuation.map_add_lt (lt a (param_bound_2 ha) _ (not_not.1 (mt (one _ (q_one_identity_bound _)) e.1)))
        (lt b (param_bound_2 hb) _ (not_not.1 (mt (one _ (q_one_identity_bound _)) e.2)))
      simp [smul_2] at this
    · intro a₀ m₀
      obtain ⟨a, m, rfl⟩ := (A_j_le_F a₀).1 m₀
      obtain ⟨n, p, hp, e⟩ := polynomial_representation_of_ring_element h.linear_vars_excluding g (lc m)
      obtain ⟨p, rfl⟩ := lift_val_eq_smul_sum p hp
      refine ⟨_, pow_mem (valuation_module hB) n, by rw [map_pow, one _ hB hh, one_pow], _, Eq.trans ?_ (flat_energy p)⟩
      rw [← V.red_pow_nat (le hB), ← V.cast_zmod_mul (pow_mem (le hB) n) (le m), ← e]; rfl
    · rw [V.cast_zmod_mul (le hs) hyV, mul_div_cancel_left₀ _ s0]
      exact ((h.closure _ _ ⊤ (fun _ => trivial) _ t').2.2.2.1 _).1 hy P (hP _ (valuation_module h_mem_adj))
  rw [V.cast_zmod_mul (le hs) hyV, mul_div_cancel_left₀ _ s0] at this
  obtain ⟨t, ht, e, m⟩ := this
  exact (hI ⟨t, ht⟩ m).ne e

end bounded_height_framework.filter_structure_shift_lift_convexity.bivariate_polynomial_evaluation
