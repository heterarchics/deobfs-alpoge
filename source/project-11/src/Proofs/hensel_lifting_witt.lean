import Proofs.mv_polynomial_weight_filtration

noncomputable section

namespace multivariate_polynomial_homogeneous.hensel_lifting_filtration
open WittVector

variable {p : ℕ} [Fact p.Prime] {A : Type} [CommRing A]

private theorem congruence_preserved_under_eval (f : Polynomial (WittVector p A)) {m : ℕ} {a b : WittVector p A}
    (h : number_field_height_closure.witt_vector_prefix_eq m a b) : number_field_height_closure.witt_vector_prefix_eq m (f.eval a) (f.eval b) := by
  rw [witt_vector_equiv_truncate] at h ⊢
  rw [← Polynomial.eval₂_hom, ← Polynomial.eval₂_hom, h]

private theorem verschiebung_congruence {j : ℕ} (θ t : WittVector p A) :
    number_field_height_closure.witt_vector_prefix_eq j (θ + verschiebung^[j] t) θ := by
  have hz : number_field_height_closure.witt_vector_prefix_eq j (verschiebung^[j] t) 0 := fun i hi => by
    rw [iterate_verschiebung_coeff_eq_zero _ hi, zero_coeff]
  rw [witt_vector_equiv_truncate] at hz ⊢
  rw [map_add, hz, map_zero, add_zero]

private theorem coeff_j_after_verschiebung_shift [CharP A p] (g : Polynomial (WittVector p A))
    {j : ℕ} (hj : 0 < j) {θ : WittVector p A} (h0 : number_field_height_closure.witt_vector_prefix_eq j (g.eval θ) 0) (t :
        WittVector p A) :
    (g.eval (θ + verschiebung^[j] t)).coeff j =
      (g.eval θ).coeff j + t.coeff 0 * ((Polynomial.derivative g).eval θ).coeff 0 ^ p ^ j := by
  obtain ⟨k, hk⟩ := g.binomExpansion θ (verschiebung^[j] t)
  have hs := eq_iterate_verschiebung (x := g.eval θ) fun i hi => (h0 i hi).trans (zero_coeff _ _ _)
  have he : g.eval (θ + verschiebung^[j] t) = verschiebung^[j] ((g.eval θ).shift j +
      t * frobenius^[j] ((Polynomial.derivative g).eval θ) +
      t * frobenius^[j] (verschiebung^[j] t * k)) := by
    rw [hk, iterate_map_add, iterate_map_add, ← iterate_verschiebung_mul_left,
      ← iterate_verschiebung_mul_left, ← hs]
    ring
  have hc := iterate_verschiebung_coeff (p := p) ((g.eval θ).shift j +
      t * frobenius^[j] ((Polynomial.derivative g).eval θ) +
      t * frobenius^[j] (verschiebung^[j] t * k)) j 0
  rw [zero_add] at hc
  rw [he, hc]
  simp only [add_coeff_zero, mul_coeff_zero, iterate_frobenius_coeff, shift_coeff, add_zero,
    iterate_verschiebung_coeff_eq_zero _ hj, zero_mul, mul_zero,
    zero_pow (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)]

private def hensel_lift_step_hensel_lifting_filtration (g : Polynomial (WittVector p A)) (j : ℕ) (θ : WittVector p A) :
    WittVector p A :=
  θ + verschiebung^[j] (teichmuller p
    (-(g.eval θ).coeff j * Ring.inverse (((Polynomial.derivative g).eval θ).coeff 0) ^ p ^ j))

private theorem hensel_lift_correctness [CharP A p] (g : Polynomial (WittVector p A)) {j : ℕ} (hj : 0 < j)
    {θ : WittVector p A} (h0 : number_field_height_closure.witt_vector_prefix_eq j (g.eval θ) 0)
    (hu : IsUnit (((Polynomial.derivative g).eval θ).coeff 0)) :
    number_field_height_closure.witt_vector_prefix_eq (j + 1) (g.eval (hensel_lift_step_hensel_lifting_filtration g j θ)) 0 ∧ number_field_height_closure.witt_vector_prefix_eq j (hensel_lift_step_hensel_lifting_filtration g j θ)
        θ := by
  refine ⟨fun i hi => ?_, verschiebung_congruence _ _⟩
  rcases Nat.lt_or_ge i j with hij | hij
  · exact congruence_preserved_under_eval g (verschiebung_congruence _ _) i hij |>.trans (h0 i hij)
  · obtain rfl : i = j := by omega
    rw [hensel_lift_step_hensel_lifting_filtration, coeff_j_after_verschiebung_shift      g hj h0, teichmuller_coeff_zero, mul_assoc,
      ← mul_pow, Ring.inverse_mul_cancel _ hu, one_pow, zero_coeff]
    ring

private def witt_vector_iterated_map (g : Polynomial (WittVector p A)) (n : ℕ) (θ : WittVector p A) :
    ℕ → WittVector p A
  | 0 => θ
  | k + 1 => hensel_lift_step_hensel_lifting_filtration g (n + k) (witt_vector_iterated_map g n θ k)

private theorem hensel_lift_step_properties [CharP A p] (g : Polynomial (WittVector p A)) {n : ℕ} (hn : 0 < n)
    {θ : WittVector p A} (h0 : number_field_height_closure.witt_vector_prefix_eq n (g.eval θ) 0)
    (hu : IsUnit (((Polynomial.derivative g).eval θ).coeff 0)) (k : ℕ) :
    number_field_height_closure.witt_vector_prefix_eq (n + k) (g.eval (witt_vector_iterated_map g n θ k)) 0 ∧ number_field_height_closure.witt_vector_prefix_eq n (witt_vector_iterated_map g n
        θ k) θ ∧
      ((Polynomial.derivative g).eval (witt_vector_iterated_map g n θ k)).coeff 0 =
        ((Polynomial.derivative g).eval θ).coeff 0 := by
  induction k with
  | zero => exact ⟨h0, fun _ _ => rfl, rfl⟩
  | succ k ih =>
    obtain ⟨ih1, ih2, ih3⟩ := ih
    obtain ⟨s1, s2⟩ := hensel_lift_correctness g (by omega) ih1 (ih3 ▸ hu)
    refine ⟨s1, fun i hi => (s2 i (by omega)).trans (ih2 i hi), ?_⟩
    rw [← ih3]
    exact congruence_preserved_under_eval _ (fun i hi => s2 i (by omega)) 0 one_pos

private theorem hensel_lift_congruence [CharP A p] (g : Polynomial (WittVector p A)) {n : ℕ}
    (hn : 0 < n) {θ : WittVector p A} (h0 : number_field_height_closure.witt_vector_prefix_eq n (g.eval θ) 0)
    (hu : IsUnit (((Polynomial.derivative g).eval θ).coeff 0)) {k l : ℕ} (exists_compatible_beta : k ≤ l) :
    number_field_height_closure.witt_vector_prefix_eq (n + k) (witt_vector_iterated_map g n θ l) (witt_vector_iterated_map g n θ k) := by
  induction l, exists_compatible_beta using Nat.le_induction with
  | base => exact fun _ _ => rfl
  | succ l exists_compatible_beta ih =>
    obtain ⟨h1, -, h3⟩ := hensel_lift_step_properties g hn h0 hu l
    have s := (hensel_lift_correctness g (by omega) h1 (h3 ▸ hu)).2
    exact fun i hi => (s i (by omega)).trans (ih i hi)

theorem hensel_lemma_witt_main_result : hensel_lemma_witt := by
  intro p _ A _ _ n g θ hn h0 hu
  set θ' : WittVector p A := WittVector.mk p fun i => (witt_vector_iterated_map g n θ (i + 1)).coeff i
  have h_theta_2 (m : ℕ) : number_field_height_closure.witt_vector_prefix_eq (m + 1) θ' (witt_vector_iterated_map g n θ (m + 1)) := fun i hi =>
    (hensel_lift_congruence g hn h0 hu (k := i + 1) (by omega) i (by omega)).symm
  refine ⟨θ', WittVector.ext fun i => ?_, fun i hi => ?_⟩
  · rw [congruence_preserved_under_eval g (h_theta_2 i) i i.lt_succ_self, (hensel_lift_step_properties g hn h0 hu (i + 1)).1 i (by omega)]
  · exact (hensel_lift_step_properties g hn h0 hu (i + 1)).2.1 i hi

end multivariate_polynomial_homogeneous.hensel_lifting_filtration
