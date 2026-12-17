module
public import Mathlib

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.derivation_height_main.prop_main_implication_group2

private theorem injective_finite_set_has_periodic_point {α : Type*} {f : α → α} (hf : Function.Injective f)
    {S : Set α} (hS : S.Finite) (is_unit_preserved_under_ring_map : Set.MapsTo f S S) {a : α} (ha : a ∈ S) :
    ∃ j : ℕ, j ≠ 0 ∧ f^[j] a = a := by
  obtain ⟨i, j, hij, h⟩ := hS.exists_lt_map_eq_of_forall_mem (f := fun n : ℕ => f^[n] a)
    (fun n => is_unit_preserved_under_ring_map.iterate n ha)
  refine ⟨j - i, by omega, hf.iterate i ?_⟩
  rw [← Function.iterate_add_apply, Nat.add_sub_cancel' hij.le]
  exact h.symm

private theorem uniform_period_on_finset {α : Type*} [DecidableEq α] (f : α → α) (T : Finset α)
    (hT : ∀ x ∈ T, ∃ j : ℕ, j ≠ 0 ∧ f^[j] x = x) : ∃ J : ℕ, J ≠ 0 ∧ ∀ x ∈ T, f^[J] x = x := by
  induction T using Finset.induction_on with
  | empty => exact ⟨1, one_ne_zero, by simp⟩
  | insert a T _ ih =>
    obtain ⟨j, hj, h_val_lt_one_2⟩ := hT a (Finset.mem_insert_self a T)
    obtain ⟨J, left_kernel_of_one_minus_eps, equiv_invariance⟩ := ih (fun x hx => hT x (Finset.mem_insert_of_mem hx))
    refine ⟨j * J, mul_ne_zero hj left_kernel_of_one_minus_eps, fun x hx => ?_⟩
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact Function.IsPeriodicPt.mul_const (f := f) h_val_lt_one_2 J
    · exact Function.IsPeriodicPt.const_mul (f := f) (equiv_invariance x hx) j

private theorem ring_equiv_iterate_eq_power {L : Type*} [Field L] (s : L ≃+* L) (n : ℕ) :
    (⇑s)^[n] = ⇑((s : L →+* L) ^ n) := by
  rw [RingHom.coe_pow]; rfl

private def periodic_points_subfield {L : Type*} [Field L] (s : L ≃+* L) : Subfield L where
  carrier := {c | ∃ J : ℕ, J ≠ 0 ∧ (⇑s)^[J] c = c}
  zero_mem' := ⟨1, one_ne_zero, map_zero s⟩
  one_mem' := ⟨1, one_ne_zero, map_one s⟩
  add_mem' := by
    rintro c d ⟨i, hi, hc⟩ ⟨j, hj, hd⟩
    have h1 : (⇑s)^[i * j] c = c := Function.IsPeriodicPt.mul_const (f := ⇑s) hc j
    have h2 : (⇑s)^[i * j] d = d := Function.IsPeriodicPt.const_mul (f := ⇑s) hd i
    refine ⟨i * j, mul_ne_zero hi hj, ?_⟩
    simp only [ring_equiv_iterate_eq_power] at h1 h2 ⊢
    rw [map_add, h1, h2]
  mul_mem' := by
    rintro c d ⟨i, hi, hc⟩ ⟨j, hj, hd⟩
    have h1 : (⇑s)^[i * j] c = c := Function.IsPeriodicPt.mul_const (f := ⇑s) hc j
    have h2 : (⇑s)^[i * j] d = d := Function.IsPeriodicPt.const_mul (f := ⇑s) hd i
    refine ⟨i * j, mul_ne_zero hi hj, ?_⟩
    simp only [ring_equiv_iterate_eq_power] at h1 h2 ⊢
    rw [map_mul, h1, h2]
  neg_mem' := by
    rintro c ⟨i, hi, hc⟩
    refine ⟨i, hi, ?_⟩
    simp only [ring_equiv_iterate_eq_power] at hc ⊢
    rw [map_neg, hc]
  inv_mem' := by
    rintro c ⟨i, hi, hc⟩
    refine ⟨i, hi, ?_⟩
    simp only [ring_equiv_iterate_eq_power] at hc ⊢
    rw [map_inv₀, hc]

private theorem periodic_points_subfield_mem_iff {L : Type*} [Field L] (s : L ≃+* L) (c : L) :
    c ∈ periodic_points_subfield s ↔ ∃ J : ℕ, J ≠ 0 ∧ (⇑s)^[J] c = c := Iff.rfl

private theorem root_of_fixed_coeff_poly_is_periodic {L : Type*} [Field L] (s : L ≃+* L) (q : Polynomial L)
    (hq : q ≠ 0) (hcoeff : ∀ n, ∃ j : ℕ, j ≠ 0 ∧ (⇑s)^[j] (q.coeff n) = q.coeff n) {z : L}
    (hz : q.IsRoot z) : ∃ j : ℕ, j ≠ 0 ∧ (⇑s)^[j] z = z := by
  classical
  obtain ⟨J, left_kernel_of_one_minus_eps, h_mem_15⟩ := uniform_period_on_finset (⇑s) (q.support.image q.coeff)
    (fun c hc => by obtain ⟨n, -, rfl⟩ := Finset.mem_image.mp hc; exact hcoeff n)
  have hqt : q.map ((s : L →+* L) ^ J) = q := by
    ext n
    rw [Polynomial.coeff_map]
    by_cases hn : n ∈ q.support
    · rw [← ring_equiv_iterate_eq_power]; exact h_mem_15 _ (Finset.mem_image_of_mem _ hn)
    · rw [Polynomial.notMem_support_iff.mp hn, map_zero]
  have hmaps : Set.MapsTo ((s : L →+* L) ^ J) (q.roots.toFinset : Set L) (q.roots.toFinset : Set L) := by
    intro x hx
    simp only [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hq, Polynomial.IsRoot.def] at hx ⊢
    rw [← hqt, Polynomial.eval_map, Polynomial.eval₂_at_apply, hx, map_zero]
  obtain ⟨m, hm, obtain_decomp⟩ := injective_finite_set_has_periodic_point (RingHom.injective _) (Finset.finite_toSet _) hmaps
    (a := z) (by simpa [Polynomial.mem_roots hq] using hz)
  refine ⟨J * m, mul_ne_zero left_kernel_of_one_minus_eps hm, ?_⟩
  rw [Function.iterate_mul, ring_equiv_iterate_eq_power]
  exact obtain_decomp

theorem uniform_period_for_algebraic_extension {E L : Type} [Field E] [Field L] [Algebra E L] (σ : E ≃+* E)
    (hσ : ∀ a, ∃ j : ℕ, j ≠ 0 ∧ σ^[j] a = a) (s : L ≃+* L)
    (hs : ∀ a, s (algebraMap E L a) = algebraMap E L (σ a)) (Y : Finset L) {j : ℕ} (hj : j ≠ 0)
    (hY : ∀ y ∈ Y, s^[j] y = y) (Z : Finset L)
    (morphism_evaluation_at_points : ∀ z ∈ Z, IsAlgebraic (IntermediateField.adjoin E (Y : Set L)) z) :
    ∃ J : ℕ, J ≠ 0 ∧ ∀ z ∈ Z, s^[J] z = z := by
  classical
  have h_semiconj_of_real : Function.Semiconj (algebraMap E L) σ s := fun x => (hs x).symm
  let K : IntermediateField E L := (periodic_points_subfield s).toIntermediateField (fun a => by
    obtain ⟨i, hi, ha⟩ := hσ a
    refine (periodic_points_subfield_mem_iff s _).mpr ⟨i, hi, ?_⟩
    rw [← h_semiconj_of_real.iterate_right i a, ha])
  have transcendence_rank_bundle : IntermediateField.adjoin E (Y : Set L) ≤ K :=
    IntermediateField.adjoin_le_iff.mpr (fun y hy => (periodic_points_subfield_mem_iff s y).mpr ⟨j, hj, hY y hy⟩)
  refine uniform_period_on_finset _ Z (fun z hz => ?_)
  obtain ⟨p, hp0, hpz⟩ := morphism_evaluation_at_points z hz
  refine root_of_fixed_coeff_poly_is_periodic s (p.map (algebraMap _ L))
    (Polynomial.map_ne_zero hp0) (fun n => ?_) ?_
  · rw [Polynomial.coeff_map]
    exact (periodic_points_subfield_mem_iff s _).mp (transcendence_rank_bundle (p.coeff n).2)
  · rw [Polynomial.IsRoot.def, Polynomial.eval_map, ← Polynomial.aeval_def]
    exact hpz

theorem alg_equiv_periodic_on_algebraic_ext {k E : Type} [Field k] [Field E] [Algebra k E] [Algebra.IsAlgebraic k E]
    (σ : E ≃ₐ[k] E) (a : E) : ∃ j : ℕ, j ≠ 0 ∧ σ^[j] a = a := by
  have ha : IsIntegral k a := (Algebra.IsAlgebraic.isAlgebraic a).isIntegral
  refine injective_finite_set_has_periodic_point σ.injective ((minpoly k a).rootSet_finite E) ?_ ?_
  · intro x hx
    rw [Polynomial.mem_rootSet] at hx ⊢
    refine ⟨hx.1, ?_⟩
    rw [show σ x = (σ : E →ₐ[k] E) x from rfl, Polynomial.aeval_algHom_apply, hx.2, map_zero]
  · rw [Polynomial.mem_rootSet]
    exact ⟨minpoly.ne_zero ha, minpoly.aeval k a⟩

end valuation_height_bounds_4.derivation_height_main.prop_main_implication_group2
