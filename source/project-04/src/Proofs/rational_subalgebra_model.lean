import Proofs.transcendence_height_bounds
import Proofs.norm_sq_ring_hom_bounds
import Proofs.integrality_valuation_criterion
import Proofs.weighted_space_partition
import Proofs.conditional_eval_hom

noncomputable section

open Set

namespace bounded_height_framework.transcendence_height_bounds

open MvPolynomial V.extended_scheme_height_properties height_bound_conjectures_2 height_bound_conjectures_2.Cone height_bound_conjectures_2.adelic_structure valuation_ring_intermediate_field
open main_multivariable_approximation (valuation_dominance_condition_main_multivariable_approximation)

theorem existence_of_rational_subalgebra_model {K ι : Type} [Field K] [CharZero K] [Finite ι] {n : ℕ} (h : existence_of_subalgebra_and_chart_discriminant_height_main) (A : cone_type ℚ K n)
    (model : Nonempty (presentation_data_descent_data_frobenius_lifting ℚ K)) (t : ι → K) : ∃ (R : Subalgebra ℚ K) (U : structure_with_polynomial_data (complex_points_of_subalgebra R) n),
      main_hypotheses_bundle_discriminant_height_main U A.next_w A.D ∧ A.tendsto_cubic_bound R ∧ ∀ i, t i ∈ R ∧ (t i)⁻¹ ∈ R := by
  let g : Fin A.M ⊕ (Fin 2 × Fin 2) ⊕ Fin A.N ⊕ (Fin A.N × Fin n) ⊕ ι → K := Sum.elim A.w
    (Sum.elim (fun p => ![0, 1] p.1 - ![0, 1] p.2) (Sum.elim A.atom_2 (Sum.elim (fun p => A.z p.1 p.2) t)))
  obtain ⟨R, U, real, hg⟩ := h ℚ K _ n A.next_w A.D (Sum.elim g fun i => (g i)⁻¹) model A.basis A.dual
  refine ⟨R, U, real, ⟨fun i => hg (.inl (.inl i)), fun i => ⟨?_, fun j => hg (.inr (.inr (.inl (i, j))))⟩, fun b =>
    ⟨hg (.inr (.inl (A.s b))), hg (.inl (.inr (.inr (.inl b)))), hg (.inr (.inr (.inr (.inl b)))),
      fun i => hg (.inr (.inr (.inr (.inr (.inl (b, i))))))⟩⟩,
    fun i => ⟨hg (.inl (.inr (.inr (.inr (.inr i))))), hg (.inr (.inr (.inr (.inr (.inr i)))))⟩⟩
  fin_cases i
  exacts [R.zero_mem, R.one_mem]

theorem main_construction_under_atlas_and_cocycles (h : cone_hypotheses) (atlas : cone_decomposition_existence_cone_fundamental_theory) (cocycles : cone_ring_condition_transfer_cone_fundamental_theory_2) (frame : derivation_valuation_bound_cone_fundamental_theory)
    (principal : cone_le_relation_axioms) (weighted_tree_extension : cone_main_closure_property) (sigma_tendsto_at_top : cone_log_nonvanishing) (form : cone_valuation_bound) (dvr_characterization_of_range : valuation_subring_avoidance_conjecture) :
    main_inductive_step_transcendence_height_bounds_2 := by
  rintro M r N m k B e X v hB ⟨j₀, ne⟩ ⟨s, q, s₀, q₀, sec⟩
  by_cases all : ∀ i, v i = 0
  · exact ⟨1, one_ne_zero, fun i O b a c d => (sec i O b a c d).imp fun u hu => ⟨hu.1, by simp [all], hu.2.2⟩⟩
  obtain ⟨i₀, hi₀⟩ := not_forall.1 all
  obtain ⟨L, ε, surjective_cover⟩ : ∃ (L : ℕ) (ε : Fin L → Fin N × Fin r × Fin (M + 1)), Function.Surjective ε :=
    ⟨_, (Fintype.equivFin _).symm, Equiv.surjective _⟩
  choose η hη using surjective_cover
  let P : cone_data_cone_fundamental_theory X.K := ⟨L, ![fun l => v (ε l).1, fun _ => 1, fun l => X.x (ε l).2.2 ^ ∑ j, e j,
    fun l => X.weighted_monomial_element B e (ε l).2.1 (ε l).2.2, fun l => X.x (ε l).2.2], 1⟩
  have w₀ : ∀ z, P.w 0 (η z) = v z.1 := fun z => show v (ε (η z)).1 = _ by rw [hη]
  have w₂ : ∀ z, P.w 2 (η z) = X.x z.2.2 ^ ∑ j, e j := fun z => show X.x (ε (η z)).2.2 ^ ∑ j, e j = _ by rw [hη]
  have w₃ : ∀ z, P.w 3 (η z) = X.weighted_monomial_element B e z.2.1 z.2.2 := fun z =>
    show X.weighted_monomial_element B e (ε (η z)).2.1 (ε (η z)).2.2 = _ by rw [hη]
  have w₄ : ∀ z, P.w 4 (η z) = X.x z.2.2 := fun z => show X.x (ε (η z)).2.2 = _ by rw [hη]
  have model : Nonempty (presentation_data_descent_data_frobenius_lifting ℚ X.K) :=
    let Y := conditional_aeval_evaluation.shifted_pair X.one X.top X.D hB ⟨j₀, ne⟩
    ⟨⟨M, Y.x, Y.x_zero, Y.x_ne, Y.adjoin_eq_top_3⟩⟩
  have trdeg : has_transcendence_basis ℚ X.K X.n := ⟨_, X.basis⟩
  obtain ⟨A, a, l, implies_sieve_eventually⟩ := atlas ℚ X.K X.n P model trdeg (fun i => ⟨η (i₀, j₀, 0), by
    fin_cases i
    exacts [(w₀ _).trans_ne hi₀, one_ne_zero, (w₂ _).trans_ne (by simp [X.one]),
      (w₃ _).trans_ne (by simpa [transcendence_data_transcendence_height_bounds_2.weighted_monomial_element, X.one] using ne), (w₄ _).trans_ne (by simp [X.one])]⟩) fun l O _ => by
    obtain ⟨b, hb, hx⟩ := X.elim_2 O
    exact ⟨η (i₀, j₀, b), (X.valuation_upper_bound_monomial hB O hb hx _ _).trans ((mul_le_of_le_one_left'
      ((O.valuation_le_one_iff _).2 (aeval_t_in_adjoin_t O hx _))).trans_eq (congrArg _ (w₂ (i₀, j₀, b)).symm))⟩
  obtain ⟨c, glue, atom_2, lead⟩ := cocycles ℚ X.K X.n P A a l implies_sieve_eventually
  obtain ⟨γ, γ₀, hγ⟩ := ((h.shift_deriv ℚ X.K X.n).2 A.D).2.2 X.D
  have hz := fun b i => (A.invert_coordinate b).2.mem i
  have regular : ∀ b i, v i ^ s * q / (P.w 4 (l b 4) ^ (k * s) * (γ * cone_weight_ratio A a b) ^ (m * s)) ∈ A.ring b := by
    intro b i
    obtain ⟨D, dual⟩ := (h.shift_deriv ℚ X.K X.n).1 (A.z b) (glue.2 b).2.1
    obtain ⟨δ, -, hδ⟩ := ((h.shift_deriv ℚ X.K X.n).2 D).2.2 A.D
    have eq : δ = A.atom_2 b := by
      have h₁ := jacobian_determinant_identity_transcendence_height_bounds_2 A.D fun i => (hz b i).2
      rw [hδ, mul_left_comm, jacobian_determinant_identity_transcendence_height_bounds_2 D fun i => (hz b i).2,
        show (Matrix.of fun i j => D j (A.z b i)) = 1 from Matrix.ext fun i j => dual i j, Matrix.det_one, mul_one] at h₁
      exact h₁
    have mono := mul_mem (show _ ∈ A.ring b from (implies_sieve_eventually b).2.2.2)
      (show _ ∈ A.ring b from ((implies_sieve_eventually b).1 2).2 (η (i₀, j₀, (ε (l b 4)).2.2)))
    rw [w₂, div_div_eq_mul_div, div_mul_div_comm, mul_right_comm, mul_div_mul_right _ _ ((implies_sieve_eventually b).1 2).1] at mono
    rw [cone_weight_ratio, ← mul_div_assoc]
    exact (sec i).mem_2 dvr_characterization_of_range hB (A.ring b) (Subalgebra.fg_def.2 ⟨_, finite_range _, rfl⟩) (A.invert_coordinate b).1
      (glue.2 b).2.2.1 (glue.2 b).2.1 (fun i => (hz b i).1) (A.invert_coordinate b).2.span D dual
      (fun u => by rw [← discriminant_eq, hγ, hδ, eq, mul_assoc]) (a b) ((implies_sieve_eventually b).1 4).1
      (fun i => w₄ (i₀, j₀, i) ▸ ((implies_sieve_eventually b).1 4).2 _) ((implies_sieve_eventually b).1 3).1 mono
  let T : Fin X.n → Fin L := fun i => η (i₀, j₀, X.T i)
  have wronskian_nonzero_3 : witness_determinant A.D (P.w 4 ∘ T) ≠ 0 := (((h.shift_deriv ℚ X.K X.n).2 A.D).2.1 trdeg _).1
    ((funext fun i => w₄ (i₀, j₀, X.T i) : P.w 4 ∘ T = X.x ∘ X.T) ▸ X.basis)
  obtain ⟨R, U, real, structure_property_gamma, ht⟩ := existence_of_rational_subalgebra_model h.existence_of_subalgebra_and_chart_height_bound_conjectures_3 A model (ι := (Fin 5 × Fin L) ⊕ Fin A.N ⊕ Fin 2)
    (Sum.elim (fun p => P.w p.1 p.2) (Sum.elim (fun b => A.σ b ^ c * cone_weight_ratio A a b)
      ![q / γ ^ (m * s), witness_determinant A.D (P.w 4 ∘ T)]))
  have hw : ∀ i l, P.w i l ∈ R ∧ (P.w i l)⁻¹ ∈ R := fun i l => ht (.inl (i, l))
  obtain ⟨b₀, -⟩ := glue.1 ⊤ fun _ => trivial
  have equivalence_implies_property_transfer : U.algebraic_independence_bounding (target A P a U c m 1 0 k) := by
    refine ⟨s, s₀, ?_⟩
    have eq : (s : ℝ) • target A P a U c m 1 0 k = target A P a U c (m * s) s 0 (k * s) := by
      funext φ
      simp only [target, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      push_cast
      ring
    rw [eq]
    refine nonvanishing_in_target_set A P a c _ s _ real structure_property_gamma.1 hw (fun b => (ht (.inr (.inl b))).1) b₀ (ht (.inr (.inl b₀))).2
      (mul_ne_zero (pow_ne_zero _ (A.ne b₀)) (atom_2 b₀).1) ((w₀ (i₀, j₀, 0)).trans_ne hi₀) rfl (q := q / γ ^ (m * s))
      (ht (.inr (.inr 0))).1 (ht (.inr (.inr 0))).2 (div_ne_zero q₀ (pow_ne_zero _ γ₀)) fun z O hO => ?_
    obtain ⟨b, hb⟩ := glue.1 O hO
    have σ₀ : A.σ b ≠ 0 := A.ne b
    have omega_singleton := (atom_2 b).1
    have x₀ := ((implies_sieve_eventually b).1 4).1
    refine ⟨(b, l b 4), (valuation_subring_division_criterion_transcendence_height_bounds_2 O (mul_ne_zero (pow_ne_zero _ (mul_ne_zero (pow_ne_zero _ σ₀) omega_singleton))
      (pow_ne_zero _ x₀))).1 ?_⟩
    convert mul_mem (hb _ (regular b (ε z.1).1))
      (pow_mem (hb (A.w (A.o z.2) / A.σ b) (Algebra.subset_adjoin ⟨A.o z.2, rfl⟩)) (c * (m * s))) using 1
    rw [show P.w 0 z.1 = v (ε z.1).1 from rfl]
    simp only [mul_pow, div_pow, ← pow_mul]
    field_simp
  have lift_growth_bounds_height_bound_implication_chain := iterative_weighted_space_containment h principal weighted_tree_extension ℚ X.K X.n c P A a l R U implies_sieve_eventually glue atom_2 lead structure_property_gamma hw real one_pos
  obtain ⟨g, hg, g₀⟩ := sigma_tendsto_at_top X.n L (complex_points_of_subalgebra R) U (fun i => complex_points_of_subalgebra.val (P.w 4 i)) T _ real.prime_homogeneous_ideal_from_evaluation
    (fun i => real.weakly_differentiable_of_norm_bounded _ (hw 4 i).1) (h.projection ℚ X.K X.n R U A.next_w (P.w 4 ∘ T) A.D real (fun i => (hw 4 _).1)
      wronskian_nonzero_3 (ht (.inr (.inr 1))).2).1 (lift_growth_bounds_height_bound_implication_chain m 1 k).1 equivalence_implies_property_transfer
  have eq : target A P a U c m 1 0 k + ((X.n : ℝ) + 1) • (fun φ => Real.log (1 + le_sq_bound (fun i => complex_points_of_subalgebra.val (P.w 4 i)) φ)) =
      target A P a U c m 1 0 (k + (X.n + 1)) := by
    funext φ
    have fatou_component : (fun i => complex_points_of_subalgebra.val (P.w 4 i) φ) = complex_points_of_subalgebra.to_int_finsupp (P.w 4) φ := rfl
    simp only [target, cone_data_cone_fundamental_theory.sigma_tendsto_at_top, height_bound_conjectures_2.le_sq_bound, fatou_component, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    push_cast
    ring
  rw [eq] at hg
  obtain ⟨f, f₀, hf⟩ := form ℚ X.K X.n c P A a l R U implies_sieve_eventually glue atom_2 lead structure_property_gamma hw real one_pos (m + 1) 1 0 _
    ⟨g, (lift_growth_bounds_height_bound_implication_chain m 1 _).2 hg, g₀⟩
  refine ⟨f * γ ^ (m + 1), mul_ne_zero f₀ (pow_ne_zero _ γ₀), fun i O b hO hb hx => ?_⟩
  obtain ⟨d, hd⟩ := glue.1 O hO.1
  obtain ⟨u, units, hu⟩ := frame ℚ X.K X.n (A.z d) (a d) A.D O fun i => ⟨hd _ (hz d i).1, (hz d i).2⟩
  replace hu : O.valuation (X.max_det_abs u) = O.valuation γ * O.valuation (cone_weight_ratio A a d) := by
    rw [← discriminant_eq, hγ, map_mul, hu]
    rfl
  have u₀ : X.max_det_abs u ≠ 0 := (map_ne_zero O.valuation).1
    (hu ▸ mul_ne_zero ((map_ne_zero _).2 γ₀) ((map_ne_zero _).2 (atom_2 d).1))
  have le := fun i => (valuation_subring_division_criterion_transcendence_height_bounds_2 O hb).1 (hx i)
  refine ⟨u, u₀, (valuation_subring_division_criterion_transcendence_height_bounds_2 O (mul_ne_zero (pow_ne_zero _ hb) (pow_ne_zero _ u₀))).2 ?_, fun ⟨j, hj⟩ => units ?_⟩
  · obtain ⟨l', hl'⟩ := hf O d hd _ (by simpa [X.one] using le 0) (fun p => le _) (η (i, j₀, 0)) (η (i, j₀, 0))
    rw [w₀, pow_one, pow_zero, mul_one, show P.w 1 l' = 1 from rfl, map_one, one_pow, one_mul] at hl'
    rw [← mul_assoc, map_mul, map_mul O.valuation (_ ^ _), map_pow, map_pow, map_pow, hu, mul_pow,
      mul_comm (O.valuation γ ^ _), ← mul_assoc]
    exact mul_le_mul' hl' le_rfl
  · have h₃ := (valuation_subring_division_criterion_transcendence_height_bounds_2 O ((implies_sieve_eventually d).1 3).1).1 (hd _ (((implies_sieve_eventually d).1 3).2 (η (i, j, b))))
    rw [w₃, X.valuation_of_weighted_monomial hB O hb, hj, div_self hb, map_one, one_pow, one_mul, one_mul, map_pow] at h₃
    refine le_trans ?_ ((valuation_subring_division_criterion_transcendence_height_bounds_2 O (Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ (hz d i).2)).1
      (hd _ (implies_sieve_eventually d).2.2.1))
    rw [map_div₀, one_le_div₀ (zero_lt_iff.2 ((map_ne_zero _).2 ((implies_sieve_eventually d).1 2).1))]
    exact ((map_pow _ _ _).trans_le (pow_le_pow_left' (le _) _)).trans h₃

end bounded_height_framework.transcendence_height_bounds
