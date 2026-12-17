import Proofs.definable_bound_truncation
noncomputable section
namespace bounded_height_framework.algebraic_independence_bounding.definable_forcing_extension
open bounded_height_framework.algebraic_independence_bounding MvPolynomial computable_polynomial_axioms_and_schanuel Encodable
open scoped Classical

variable {G : ℕ → ℕ}

theorem forcing_trivial_predicate (L : computable_complexity_class G) {Γ : reduction_problem_data} (p : Γ.P → Prop) : norm_decomposition Γ fun π _ => p π :=
  ⟨fun _ => G 0, .const _, fun π => ⟨fun _ => p π, L.pure _ _ 0, fun _ _ _ => Iff.rfl⟩⟩

theorem forcing_negation (hG : admissible_growth G) (L : computable_complexity_class G) {Γ : reduction_problem_data} {R : ∀ π, Γ.X π → Prop} (h : norm_decomposition Γ R) :
    norm_decomposition Γ fun π x => ¬R π x := by
  obtain ⟨c, hc, h⟩ := h
  refine ⟨fun π => G (c π), hG.comp hc, fun π => ?_⟩
  obtain ⟨R', d, e⟩ := h π
  exact ⟨fun y => ¬R' y, L.not _ _ _ d, fun x y r => not_congr (e x y r)⟩

theorem forcing_conjunction (hG : admissible_growth G) (L : computable_complexity_class G) {Γ : reduction_problem_data} {R S : ∀ π, Γ.X π → Prop} (h : norm_decomposition Γ R) (h' : norm_decomposition Γ S) :
    norm_decomposition Γ fun π x => R π x ∧ S π x := by
  obtain ⟨c, hc, h⟩ := h
  obtain ⟨c', hc', h'⟩ := h'
  refine ⟨fun π => G (max (c π) (c' π) + 2), hG.comp ((hc.max hc').add (.const 2)), fun π => ?_⟩
  obtain ⟨R', d, e⟩ := h π
  obtain ⟨S', d', e'⟩ := h' π
  exact ⟨fun y => R' y ∧ S' y, definable_conjunction_bound L (definable_monotone_in_bound d (le_max_left _ _)) (definable_monotone_in_bound d' (le_max_right _ _)),
    fun x y r => and_congr (e x y r) (e' x y r)⟩

theorem forcing_disjunction (hG : admissible_growth G) (L : computable_complexity_class G) {Γ : reduction_problem_data} {R S : ∀ π, Γ.X π → Prop} (h : norm_decomposition Γ R) (h' : norm_decomposition Γ S) :
    norm_decomposition Γ fun π x => R π x ∨ S π x :=
  (forcing_negation hG L (forcing_conjunction hG L (forcing_negation hG L h) (forcing_negation hG L h'))).congr fun _ _ => by tauto

theorem forcing_implication (hG : admissible_growth G) (L : computable_complexity_class G) {Γ : reduction_problem_data} {R S : ∀ π, Γ.X π → Prop} (h : norm_decomposition Γ R) (h' : norm_decomposition Γ S) :
    norm_decomposition Γ fun π x => R π x → S π x :=
  (forcing_disjunction hG L (forcing_negation hG L h) h').congr fun _ _ => by tauto

theorem forcing_iff (hG : admissible_growth G) (L : computable_complexity_class G) {Γ : reduction_problem_data} {R S : ∀ π, Γ.X π → Prop} (h : norm_decomposition Γ R) (h' : norm_decomposition Γ S) :
    norm_decomposition Γ fun π x => R π x ↔ S π x :=
  (forcing_conjunction hG L (forcing_implication hG L h h') (forcing_implication hG L h' h)).congr fun _ _ => by tauto

theorem forcing_universal_quantifier (hG : admissible_growth G) (L : computable_complexity_class G) {Γ : reduction_problem_data} {J : Γ.P → Type} {R : ∀ π, Γ.X π → J π → Prop}
    (left_kernel_of_one_minus_eps : uniform_measure_bound J) (h : norm_decomposition (Γ.top_index J) fun p x => R p.1 x p.2) : norm_decomposition Γ fun π x => ∀ j, R π x j := by
  obtain ⟨c, hc, h⟩ := h
  obtain ⟨c', hc', le⟩ := hc.exists_bound_on_sigma
  refine ⟨fun π => G (max (c' π) (Nat.card (J π))), hG.comp (hc'.max left_kernel_of_one_minus_eps.2), fun π => ?_⟩
  have := left_kernel_of_one_minus_eps.1 π
  choose R' d e using fun j : J π => h ⟨π, j⟩
  exact ⟨fun y => ∀ j, R' j y, L.all _ _ _ _ (le_max_right _ _) fun j =>
    definable_monotone_in_bound (d j) ((le π j).trans (le_max_left _ _)), fun x y r => forall_congr' fun j => e j x y r⟩

theorem exists_witness_from_sigma (hG : admissible_growth G) (L : computable_complexity_class G) {Γ : reduction_problem_data} {J : Γ.P → Type} {R : ∀ π, Γ.X π → J π → Prop}
    (left_kernel_of_one_minus_eps : uniform_measure_bound J) (h : norm_decomposition (Γ.top_index J) fun p x => R p.1 x p.2) : norm_decomposition Γ fun π x => ∃ j, R π x j :=
  (forcing_negation hG L (forcing_universal_quantifier hG L left_kernel_of_one_minus_eps (forcing_negation hG L h))).congr fun _ _ => not_forall_not.symm

theorem fin_val_is_bounded {P : Type} [has_nat_size P] {n : P → ℕ} (hn : admissible_growth n) :
    admissible_growth fun p : (Σ π, Fin (n π + 1)) => p.2.val :=
  (hn.comp (admissible_growth.approx_pi admissible_growth.id')).weight_dominate fun p => Nat.lt_succ_iff.mp p.2.isLt

theorem forall_bounded_from_sigma (hG : admissible_growth G) (L : computable_complexity_class G) {Γ : reduction_problem_data} {n : Γ.P → ℕ} {R : ∀ π, Γ.X π → ℕ → Prop} (hn : admissible_growth n)
    (h : norm_decomposition (Γ.top_index fun π => Fin (n π + 1)) fun p x => R p.1 x p.2.val) : norm_decomposition Γ fun π x => ∀ j ≤ n π, R π x j :=
  (forcing_universal_quantifier hG L (uniform_measure_bound.fin (hn.add (.const 1))) h).congr fun _ _ =>
    ⟨fun h j => h j.val (Nat.lt_succ_iff.mp j.isLt), fun h j hj => h ⟨j, Nat.lt_succ_of_le hj⟩⟩

theorem exists_bounded_from_sigma (hG : admissible_growth G) (L : computable_complexity_class G) {Γ : reduction_problem_data} {n : Γ.P → ℕ} {R : ∀ π, Γ.X π → ℕ → Prop} (hn : admissible_growth n)
    (h : norm_decomposition (Γ.top_index fun π => Fin (n π + 1)) fun p x => R p.1 x p.2.val) : norm_decomposition Γ fun π x => ∃ j ≤ n π, R π x j :=
  (exists_witness_from_sigma hG L (R := fun π x (j : Fin (n π + 1)) => R π x j.val) (uniform_measure_bound.fin (hn.add (.const 1))) h).congr fun _ _ =>
    ⟨fun ⟨j, hj, h⟩ => ⟨⟨j, Nat.lt_succ_of_le hj⟩, h⟩, fun ⟨j, hj⟩ => ⟨j.val, Nat.lt_succ_iff.mp j.isLt, hj⟩⟩

theorem compose_extension_properties (hG : admissible_growth G) (L : computable_complexity_class G) {Γ : reduction_problem_data} {Y : ∀ π, Γ.X π → Type 1} {W : Γ.P → Type}
    {r : ∀ π x, Y π x → (W π → ℂ) → Prop} {hh : ∀ π x a, ∃ y, r π x a y} {R : ∀ π x, Y π x → Prop}
    (h1 : norm_decomposition (Γ.color_count W) fun π x => ∃ a, r π x.1 a x.2) (h2 : norm_decomposition (Γ.ext Y W r hh) fun π x => R π x.1 x.2) :
    norm_decomposition Γ fun π x => ∃ a, R π x a := by
  obtain ⟨c, hc, h1⟩ := h1
  obtain ⟨d, hd, h2⟩ := h2
  refine ⟨fun π => G (G (max (c π) (d π) + 2)), hG.comp (hG.comp ((hc.max hd).add (.const 2))), fun π => ?_⟩
  obtain ⟨local_term_lattice_bound, d1, e1⟩ := h1 π
  obtain ⟨galois_root_adjoin, d2, e2⟩ := h2 π
  refine ⟨fun y => ∃ w, local_term_lattice_bound (Sum.elim y w) ∧ galois_root_adjoin (Sum.elim y w),
    L.ex _ _ _ _ (definable_conjunction_bound L (definable_monotone_in_bound d1 (le_max_left _ _)) (definable_monotone_in_bound d2 (le_max_right _ _))), fun x y hr => ?_⟩
  constructor
  · rintro ⟨a, ha⟩
    obtain ⟨w, hw⟩ := hh π x a
    exact ⟨w, (e1 (x, w) (Sum.elim y w) ⟨hr, rfl⟩).1 ⟨a, hw⟩, (e2 ⟨x, a⟩ (Sum.elim y w) ⟨hr, hw⟩).1 ha⟩
  · rintro ⟨w, hw1, exists_lift_with_decomposition⟩
    obtain ⟨a, ha⟩ := (e1 (x, w) (Sum.elim y w) ⟨hr, rfl⟩).2 hw1
    exact ⟨a, (e2 ⟨x, a⟩ (Sum.elim y w) ⟨hr, ha⟩).2 exists_lift_with_decomposition⟩

theorem transfer_property_via_extension {Γ : reduction_problem_data} {Y : ∀ π, Γ.X π → Type 1} {W : Γ.P → Type}
    {r : ∀ π x, Y π x → (W π → ℂ) → Prop} {hh : ∀ π x a, ∃ y, r π x a y} {R : ∀ π x, Y π x → Prop}
    {R' : ∀ π, Γ.X π → (W π → ℂ) → Prop} (h : norm_decomposition (Γ.color_count W) fun π x => R' π x.1 x.2)
    (e : ∀ π x a y, r π x a y → (R π x a ↔ R' π x y)) : norm_decomposition (Γ.ext Y W r hh) fun π x => R π x.1 x.2 := by
  obtain ⟨c, hc, h⟩ := h
  refine ⟨c, hc, fun π => ?_⟩
  obtain ⟨local_term_lattice_bound, d1, e1⟩ := h π
  exact ⟨local_term_lattice_bound, d1, fun x y hr => (e π x.1 x.2 _ hr.2).trans (e1 (x.1, y ∘ Sum.inr) y ⟨hr.1, rfl⟩)⟩

theorem exists_witness_from_W_extension (hG : admissible_growth G) (L : computable_complexity_class G) {Γ : reduction_problem_data} {W : Γ.P → Type} {R : ∀ π, Γ.X π → (W π → ℂ) → Prop}
    (h : norm_decomposition (Γ.color_count W) fun π x => R π x.1 x.2) : norm_decomposition Γ fun π x => ∃ a, R π x a := by
  obtain ⟨c, hc, h⟩ := h
  refine ⟨fun π => G (c π), hG.comp hc, fun π => ?_⟩
  obtain ⟨R', d, e⟩ := h π
  exact ⟨fun y => ∃ w, R' (Sum.elim y w), L.ex _ _ _ _ d, fun x y r =>
    ⟨fun ⟨a, ha⟩ => ⟨a, (e (x, a) (Sum.elim y a) ⟨r, rfl⟩).1 ha⟩,
      fun ⟨w, hw⟩ => ⟨w, (e (x, w) (Sum.elim y w) ⟨r, rfl⟩).2 hw⟩⟩⟩

theorem forall_witness_from_W_extension (hG : admissible_growth G) (L : computable_complexity_class G) {Γ : reduction_problem_data} {W : Γ.P → Type} {R : ∀ π, Γ.X π → (W π → ℂ) → Prop}
    (h : norm_decomposition (Γ.color_count W) fun π x => R π x.1 x.2) : norm_decomposition Γ fun π x => ∀ a, R π x a :=
  (forcing_negation hG L (exists_witness_from_W_extension hG L (forcing_negation hG L h))).congr fun _ _ => not_exists_not.symm

theorem W_extension_surjective (L : computable_complexity_class G) {Γ : reduction_problem_data} (W : Γ.P → Type) : is_section_with_fiber (Γ.color_count W) W fun _ x => x.2 :=
  ⟨fun _ => G (mv_poly_size (X true - X false : MvPolynomial Bool ℤ)), .const _, fun p =>
    ⟨fun y => y (.inr ()) = y (.inl (.inr p.2)), definable_equality_of_variables L _ _, fun _ _ r =>
      Eq.congr (congrFun r.2 ()) (congrFun r.1.2 p.2)⟩⟩

theorem unit_extension_surjective (L : computable_complexity_class G) {Γ : reduction_problem_data} : is_section_transcendence_main_implications (Γ.color_count fun _ => Unit) fun _ x => x.2 () :=
  (W_extension_surjective L (Γ := Γ) fun _ => Unit).forget_2 (.id_2 _) fun _ => ()

theorem exists_complex_witness_unit_extension (hG : admissible_growth G) (L : computable_complexity_class G) {Γ : reduction_problem_data} {R : ∀ π, Γ.X π → ℂ → Prop}
    (h : norm_decomposition (Γ.color_count fun _ => Unit) fun π x => R π x.1 (x.2 ())) : norm_decomposition Γ fun π x => ∃ a, R π x a :=
  (exists_witness_from_W_extension hG L h).congr fun _ _ => ⟨fun ⟨a, ha⟩ => ⟨fun _ => a, ha⟩, fun ⟨a, ha⟩ => ⟨a (), ha⟩⟩

theorem forall_complex_witness_unit_extension (hG : admissible_growth G) (L : computable_complexity_class G) {Γ : reduction_problem_data} {R : ∀ π, Γ.X π → ℂ → Prop}
    (h : norm_decomposition (Γ.color_count fun _ => Unit) fun π x => R π x.1 (x.2 ())) : norm_decomposition Γ fun π x => ∀ a, R π x a :=
  (forcing_negation hG L (exists_complex_witness_unit_extension hG L (forcing_negation hG L h))).congr fun _ _ => not_exists_not.symm

theorem aeval_zero_on_nonvanishing_polys (hG : admissible_growth G) (L : computable_complexity_class G) {Γ : reduction_problem_data} {W : Γ.P → Type} (p : ∀ π, MvPolynomial (W π) ℤ)
    (hp : admissible_growth fun π => mv_poly_size (p π)) : norm_decomposition (Γ.color_count W) fun π x => aeval x.2 (p π) = 0 :=
  ⟨fun π => G (mv_poly_size (p π)), hG.comp hp, fun π =>
    ⟨_, (L.zero (W π) (p π) _ le_rfl).reindex_chain Sum.inr, fun _ _ r =>
      Iff.of_eq (congrArg (fun z => aeval z (p π) = 0) r.2)⟩⟩

end bounded_height_framework.algebraic_independence_bounding.definable_forcing_extension
