import Proofs.derivation_presentation_structure
import Proofs.transcendental_valuation_bounds

noncomputable section
namespace bounded_height_framework.smooth_proper_integral_curve.extended_curve_data.main_theorems_and_valuation_conditions
open Polynomial IntermediateField KaehlerDifferential NumberField Height height_bound_conjectures_2

section
variable {k K : Type} [Field k] [Field K] [Algebra k K] {T g : K} {W : ValuationSubring K} {q : k[X]}

theorem valuation_mul_lt_one_or_valuation_subring_arithmetic (h : W.valuation (T * g) < 1) : W.valuation T < 1 ∨ W.valuation g < 1 := by
  by_contra! c
  exact h.not_ge (map_mul W.valuation T g ▸ one_le_mul c.1 c.2)

theorem evaluation_of_sl2_at_point (hW : Over k W) (h : T ∈ W) (hq : q ≠ 0) (l : W.valuation (aeval T q) < 1) :
    ∃ r, Irreducible r ∧ r ∣ q ∧ W.valuation (aeval T r) < 1 := by
  induction q using WfDvdMonoid.induction_on_irreducible with
  | zero => exact (hq rfl).elim
  | unit u hu =>
    obtain ⟨s, hs⟩ := hu.exists_left_inv
    have := valuation_mul_lt_one_bivariate_polynomial_evaluation (aeval_fin_bot_in_adjoin hW h s) l
    rw [← map_mul, hs, map_one, map_one] at this
    exact this.false.elim
  | mul a i ha hi ih =>
    refine (valuation_mul_lt_one_or_valuation_subring_arithmetic (map_mul (aeval T) i a ▸ l)).elim (fun l => ⟨i, hi, dvd_mul_right _ _, l⟩) fun l => ?_
    obtain ⟨r, hr, d, l⟩ := ih ha l
    exact ⟨r, hr, d.mul_left _, l⟩

theorem valuation_approximation_multiplicative (hW : Over k W) {a c : k} (h : W.valuation (g - algebraMap k K a) < 1)
    (h' : W.valuation (T - algebraMap k K c) < 1) (m : ℕ) :
    W.valuation (g * T ^ m - algebraMap k K (a * c ^ m)) < 1 := by
  induction m with
  | zero => simpa using h
  | succ m ih =>
    convert W.valuation.map_add_lt (valuation_mul_lt_one_bivariate_polynomial_evaluation (div_by_val_lt_mem_V hW h') ih) (valuation_mul_lt_one_bivariate_polynomial_evaluation (hW (a * c ^ m)) h') using 2
    simp only [map_mul, map_pow]; ring

theorem valuation_discriminant_nonnegativity (hg : k⟮T⟯ = ⊤) (hW : Over k W) {m : ℕ} (hm : 0 < m) {c d : K}
    (inj : Function.Injective fun s : K => s • omega_tprod k m (D k K T)) (l : W.valuation g < 1) (hc : c ∈ W) (e : T = g * c)
    (finset_product_norm_ratio : D k K g = d • D k K T) : ¬ W.valuation d < 1 := fun ld => by
  obtain ⟨d', hd', sigma_involution⟩ := nonvanishing_j_bound hg hW (e ▸ mul_mem ((W.valuation_le_one_iff _).1 l.le) hc) hc
  have h : D k K T = (d' * g + c * d) • D k K T := by
    conv_lhs => rw [e, Derivation.leibniz, finset_product_norm_ratio, sigma_involution, smul_smul, smul_smul, ← add_smul, mul_comm g]
  have h2 : (d' * g + c * d) ^ m = 1 := inj (by dsimp only; rw [← kaehler_differential_smul_height_kahler_differential_bounds, ← h, one_smul])
  have := pow_lt_one' (W.valuation.map_add_lt (valuation_mul_lt_one_bivariate_polynomial_evaluation hd' l) (valuation_mul_lt_one_bivariate_polynomial_evaluation hc ld)) hm.ne'
  rw [← map_pow, h2, map_one] at this
  exact this.false

theorem constant_coeff_eq_scalar (hW : Over k W) (l : W.valuation T < 1) {n N : ℕ} {β : Fin n → k} {a : k}
    (e : g * aeval T (den β ^ N) = aeval T q) (h : W.valuation (g - algebraMap k K a) < 1) : q.coeff 0 = a := by
  have := eval_zero_of_aeval_zero (a := 0) (q := q - den β ^ N * C a) hW (by simpa using l) (by
    rw [map_sub, map_mul, ← e, aeval_C, mul_comm, ← mul_sub]
    exact valuation_mul_lt_one_bivariate_polynomial_evaluation (aeval_fin_bot_in_adjoin hW ((W.valuation_le_one_iff _).1 l.le) _) h)
  simpa [den, eval_prod, sub_eq_zero, coeff_zero_eq_eval_zero] using this

theorem adjoin_theta_is_top (h : k⟮g⟯ = ⊤) {S : IntermediateField k K} (m : g ∈ S) : S = ⊤ :=
  eq_top_iff.2 (h ▸ adjoin_simple_le_iff.2 m)

end

variable (b : derivation_interpolation_data.main_structure) {F : Type} [Field F]
include b

theorem valuation_subring_bijection_existence (C : smooth_proper_integral_curve F) : ∃ e : C.X ≃ {W : ValuationSubring C.field // Over F W},
    (∀ y f, f ∈ (e y).1 ↔ f ∈ stalk_image_subring y) ∧ (∀ y f, integral_element_at_point y f ↔ (e y).1.valuation f < 1) ∧
    (∀ x : C.pointed_stalk_hom, (e x.sequence_term).1 ∈ nonempty_extension_existence_valuation_ideal_multiplicative_properties F C.field) ∧ Function.Injective (pointed_stalk_hom.sequence_term (C := C)) ∧
      ∀ (y : C.X), ∀ u ∉ stalk_image_subring y, Transcendental F u := by
  obtain ⟨-, e, he⟩ := b.valuation_local_props F C
  obtain ⟨e', coroot_commutes_with_other_e⟩ := b.opaque_main_result_conclusion F C
  have h (x : C.pointed_stalk_hom) : (e x.sequence_term).1 = e' x := ValuationSubring.toSubring_injective ((he _).1.trans (coroot_commutes_with_other_e x).symm)
  refine ⟨e, fun y f => (he y).1 ▸ Iff.rfl, fun y => (b.chi_norm_sq_vanishes F C y _ (he y).1).1, fun x => h x ▸ (e' x).2,
    fun x x' c => e'.injective (Subtype.ext (by rw [← h, ← h, c])), fun y u hu a => hu ?_⟩
  obtain ⟨c, rfl⟩ := b.alg_lift F C u a
  exact (he y).1 ▸ (e y).2 c

theorem pair_membership_from_valuation {P : Pair F} {u : P.C.field} {f : F[X]} (h : P.monic_polynomial_divisibility_characterization u f) {z : P.C.X}
    (l : integral_element_at_point z (aeval u f)) : z ∈ P.Δ := by
  obtain ⟨e, -, frame_derivative_formula, -⟩ := valuation_subring_bijection_existence b P.C
  obtain ⟨hg, -, m, hf⟩ := h
  simp only [frame_derivative_formula] at hf l
  have hz := monic_poly_small_valuation_implies_T_in_W (e z).2 m l
  obtain ⟨r, hr, ⟨s, hs⟩, left_right_mul⟩ := evaluation_of_sl2_at_point (e z).2 hz m.ne_zero l
  have : ¬ f ∣ s := fun d => hr.not_isUnit (isUnit_of_dvd_one ((mul_dvd_mul_iff_right
    (right_ne_zero_of_mul (hs ▸ m.ne_zero))).1 (by rwa [← hs, one_mul])))
  simp only [hf, not_forall] at this
  obtain ⟨y, hy, ly⟩ := this
  have restrict_to_left_component := (hf f).1 dvd_rfl y hy
  have hu := monic_poly_small_valuation_implies_T_in_W (e y).2 m restrict_to_left_component
  replace restrict_to_left_component := (valuation_mul_lt_one_or_valuation_subring_arithmetic (by rwa [hs, map_mul] at restrict_to_left_component)).resolve_right ly
  exact e.injective (Subtype.ext (le_antisymm (valuation_ring_ordering_by_irreducible hg (e y).2 hu (e z).2 hz hr restrict_to_left_component left_right_mul)
    (valuation_ring_ordering_by_irreducible hg (e z).2 hz (e y).2 hu hr left_right_mul restrict_to_left_component))) ▸ hy

theorem height_bound_with_distinct_values (M : differential_operator_structure.local_existence_statement) [NumberField F] {C : smooth_proper_integral_curve F} {x : C.pointed_stalk_hom} {n m : ℕ} {y : Fin n → C.X}
    {U : C.field} {α : Fin n → F} {i j : Fin n} (hα : α j ≠ α i) (hm : 0 < m) (hU : F⟮U⟯ = ⊤)
    (hx : U ∉ stalk_image_subring x.sequence_term) (hy : ∀ l, integral_element_at_point (y l) (U - algebraMap F _ (α l))) :
    height_bound_inequality_field_extension_valuation x (Set.range y) m (m * pairwise_difference_log_height α) := by
  obtain ⟨e, he, frame_derivative_formula, hp, -, ht⟩ := valuation_subring_bijection_existence b C
  intro t s a s' a' par hs hs' fin
  have hW := (e x.sequence_term).2
  have h0 : U - algebraMap F _ (α i) ∉ (e x.sequence_term).1 := fun c => hx ((he _ _).1 (by simpa using add_mem c (hW (α i))))
  have h1 : U - algebraMap F _ (α i) ≠ 0 := fun c => h0 (c ▸ zero_mem _)
  have h_lattice_le_t := not_mem_implies_inverse_valuation_lt_one h0
  have hT : Transcendental F (U - algebraMap F _ (α i))⁻¹ := fun c =>
    ht _ _ (mt (he _ _).2 h0) (IsAlgebraic.inv_iff.1 c)
  have hg : F⟮(U - algebraMap F _ (α i))⁻¹⟯ = ⊤ := adjoin_theta_is_top hU (by
    simpa using add_mem (inv_mem (mem_adjoin_simple_self F (U - algebraMap F _ (α i))⁻¹))
      (_root_.algebraMap_mem _ (α i)))
  have hβ (l) : aeval (U - algebraMap F _ (α i))⁻¹ (1 - .C (α l - α i) * .X : F[X]) =
      (U - algebraMap F _ (α i))⁻¹ * (U - algebraMap F _ (α l)) := by
    simp only [map_sub, map_one, map_mul, aeval_C, aeval_X]; field_simp; ring
  generalize (U - algebraMap F _ (α i))⁻¹ = T at h_lattice_le_t hT hg hβ
  have image_in_domain := (ValuationSubring.valuation_le_one_iff _ _).1 h_lattice_le_t.le
  obtain ⟨inj, mass⟩ := (b.transcendental_periodicity_condition_holds F C m).2 T hT
  have lt := (frame_derivative_formula _ _).1 ((par t).2 ⟨1, one_mem _, (mul_one t).symm⟩)
  obtain ⟨d, hd, finset_product_norm_ratio⟩ := nonvanishing_j_bound hg hW image_in_domain ((ValuationSubring.valuation_le_one_iff _ _).1 lt.le)
  obtain ⟨ε, hε⟩ := (hp x).2 d hd
  have ε0 : ε ≠ 0 := by
    rintro rfl
    obtain ⟨c, hc, e_map_i_idempotent⟩ := (par T).1 ((frame_derivative_formula _ _).2 h_lattice_le_t)
    exact valuation_discriminant_nonnegativity hg hW hm inj.1 lt ((he _ _).2 hc) e_map_i_idempotent finset_product_norm_ratio (by simpa using hε)
  have eq (s : C.field) : s • omega_tprod F m (D F _ t) = (s * d ^ m) • omega_tprod F m (D F _ T) := by
    rw [finset_product_norm_ratio, kaehler_differential_smul_height_kahler_differential_bounds, mul_smul]
  have key {s a} (h : periodic_function_structure x (Set.range y) m t s a) : ∃ (p : F[X]) (N : ℕ),
      s * d ^ m * aeval T (den (fun l => α l - α i) ^ N) = aeval T p ∧ p.coeff 0 = a * ε ^ m := by
    obtain ⟨p, N, poly_range_in_domain⟩ := is_special_scaling (g := s * d ^ m) (q := den fun l => α l - α i) hT hg fun W hW threshold_max_approximation_framework => by
      obtain ⟨z, hz⟩ := e.surjective ⟨W, hW⟩
      obtain rfl : (e z).1 = W := congrArg _ hz
      by_cases c : z ∈ Set.range y
      · obtain ⟨l, rfl⟩ := c
        rw [den, ← Finset.prod_erase_mul _ _ (Finset.mem_univ l), map_mul, hβ]
        exact .inr (valuation_mul_lt_one_bivariate_polynomial_evaluation (aeval_fin_bot_in_adjoin hW threshold_max_approximation_framework _) (valuation_mul_lt_one_bivariate_polynomial_evaluation threshold_max_approximation_framework ((frame_derivative_formula _ _).1 (hy l))))
      · have := (Submodule.mem_iInf _).1 ((Submodule.mem_iInf _).1 h.1 z) c
        obtain ⟨c, hc, e_map_i_idempotent⟩ := monomials_span_adjoin hg hW threshold_max_approximation_framework
          (by rwa [show ((e z).1 : Set C.field) = stalk_image_subring z from Set.ext (he z)])
        exact .inl (inj.1 ((eq s).symm.trans e_map_i_idempotent) ▸ hc)
    exact ⟨p, N, poly_range_in_domain, constant_coeff_eq_scalar hW h_lattice_le_t poly_range_in_domain (valuation_approximation_multiplicative hW ((frame_derivative_formula _ _).1 h.2.1) hε m)⟩
  refine (norm_sum_le_sup (x := fun p : Fin n × Fin n => ε⁻¹ * (α p.1 - α p.2))
    (fun c => mul_ne_zero (inv_ne_zero ε0) (sub_ne_zero.2 hα) (congrFun c (j, i)))
    (fun v => ⟨(hs v).1.2.2, absolute_value_of_a_bound hα ε0 v.1 fun R hR le => ?_⟩)
    (fun v => ⟨(hs' v).1.2.2, absolute_value_of_a_bound hα ε0 v.1 fun R hR le => ?_⟩) fin).trans_eq
    (congrArg _ (logHeight_smul_eq_logHeight _ (inv_ne_zero ε0)))
  · obtain ⟨p, N, poly_range_in_domain, e0⟩ := key (hs v).1
    rw [← e0]
    refine (v.norm_embedding_eq _).symm.trans_le (constant_coefficient_norm_bound_number_field M hT hg v.embedding hm hR
      (fun l => (v.norm_embedding_eq _).trans_le (le l)) poly_range_in_domain ?_)
    rw [← b.lindelof_match, mass _ _ _ _ hm (eq _).symm]
    exact (hs v).2 _ v.mk_embedding
  · obtain ⟨p, N, poly_range_in_domain, e0⟩ := key (hs' v).1
    rw [← e0]
    exact multilinear_map_adelic_bound hT hg v.add_le hR le poly_range_in_domain inj.1 (by rw [← eq]; exact (hs' v).2)

end bounded_height_framework.smooth_proper_integral_curve.extended_curve_data.main_theorems_and_valuation_conditions
