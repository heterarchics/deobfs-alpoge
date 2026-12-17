import Mathlib
import Proofs.lie_adjugation_intertwining_3

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.lie_adjugation_intertwining
open Matrix

theorem add_circle_rational_zero_iff_divisibility (a : ℤ) (q : ℕ) (hq : 0 < q) :
    (((a : ℚ) / q : ℚ) : AddCircle (1 : ℚ)) = 0 ↔ (q : ℤ) ∣ a := by
  have hq' : (q : ℚ) ≠ 0 := by exact_mod_cast hq.ne'
  rw [AddCircle.coe_eq_zero_iff]
  constructor
  · rintro ⟨z, hz⟩
    refine ⟨z, ?_⟩
    rw [zsmul_eq_mul, mul_one, eq_div_iff hq'] at hz
    exact_mod_cast (by linarith : (a : ℚ) = (q : ℚ) * z)
  · rintro ⟨z, rfl⟩
    refine ⟨z, ?_⟩
    rw [zsmul_eq_mul, mul_one]
    push_cast
    rw [mul_div_right_comm, div_self hq', one_mul]

theorem nonmember_lattice_modular_witness {m : ℕ} (L : Submodule ℤ (Fin m → ℤ)) (w : Fin m → ℤ) (hw : w ∉ L) :
    ∃ q : ℕ, 0 < q ∧ ∃ ν : Fin m → ℤ, ¬ (q : ℤ) ∣ ν ⬝ᵥ w ∧ ∀ x ∈ L, (q : ℤ) ∣ ν ⬝ᵥ x := by
  have kernel_nonzero : L.mkQ w ≠ 0 := by
    rwa [Submodule.mkQ_apply, Ne, Submodule.Quotient.mk_eq_zero]
  obtain ⟨c, hc⟩ := CharacterModule.exists_character_apply_ne_zero_of_ne_zero kernel_nonzero
  let c' : ((Fin m → ℤ) ⧸ L) →+ AddCircle (1 : ℚ) := c
  let χ : (Fin m → ℤ) →+ AddCircle (1 : ℚ) := c'.comp L.mkQ.toAddMonoidHom
  let e : Fin m → Fin m → ℤ := fun k j => if k = j then 1 else 0
  have hr : ∀ k, ∃ r : ℚ, (r : AddCircle (1 : ℚ)) = χ (e k) := fun k =>
    QuotientAddGroup.mk_surjective _
  choose r hr using hr
  have main_conjunction_third_group_holds : ∀ s : ℚ, (s : AddCircle (1 : ℚ)) = QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℚ)) s :=
    fun _ => rfl
  have key : ∀ x : Fin m → ℤ, χ x = ((∑ k, (x k : ℚ) * r k : ℚ) : AddCircle (1 : ℚ)) := by
    intro x
    conv_lhs => rw [pi_eq_sum_univ x]
    rw [map_sum, main_conjunction_third_group_holds, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_zsmul, ← zsmul_eq_mul, map_zsmul, ← main_conjunction_third_group_holds, hr k]
  let q : ℕ := ∏ k, (r k).den
  have hq : 0 < q := Finset.prod_pos fun k _ => (r k).den_pos
  have hq' : (q : ℚ) ≠ 0 := by exact_mod_cast hq.ne'
  let ν : Fin m → ℤ := fun k => (r k).num * ((q / (r k).den : ℕ) : ℤ)
  have hν : ∀ k, ((ν k : ℤ) : ℚ) = r k * q := by
    intro k
    have hd : (r k).den ∣ q := Finset.dvd_prod_of_mem _ (Finset.mem_univ k)
    have moller_character_formula : ((r k).den : ℚ) ≠ 0 := by exact_mod_cast (r k).den_ne_zero
    simp only [ν, Int.cast_mul, Int.cast_natCast]
    rw [Nat.cast_div hd moller_character_formula]
    calc ((r k).num : ℚ) * (q / (r k).den) = ((r k).num / (r k).den) * q := by ring
      _ = r k * q := by rw [Rat.num_div_den]
  have hχ : ∀ x : Fin m → ℤ, χ x = ((((ν ⬝ᵥ x : ℤ) : ℚ) / q : ℚ) : AddCircle (1 : ℚ)) := by
    intro x
    rw [key x]
    congr 1
    simp only [dotProduct, Int.cast_sum, Int.cast_mul, Finset.sum_div, hν]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [eq_div_iff hq']
    ring
  refine ⟨q, hq, ν, ?_, ?_⟩
  · rw [← add_circle_rational_zero_iff_divisibility _ _ hq, ← hχ]
    exact hc
  · intro x hx
    rw [← add_circle_rational_zero_iff_divisibility _ _ hq, ← hχ]
    show c (L.mkQ x) = 0
    rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero L).2 hx, map_zero]

theorem lift_modular_witness_to_multiple {m : ℕ} (u : Fin m → Fin m → ℤ) (S : Set (Fin m)) (i : Fin m) (q Q : ℕ) (hQ : 0 < Q)
    (h_mem_3 : q ∣ Q) (h : ∃ ν : Fin m → ℤ, ¬ (q : ℤ) ∣ ν ⬝ᵥ u i ∧ ∀ j ∈ S, (q : ℤ) ∣ ν ⬝ᵥ u j) :
    ∃ ν : Fin m → ℤ, ¬ (Q : ℤ) ∣ ν ⬝ᵥ u i ∧ ∀ j ∈ S, (Q : ℤ) ∣ ν ⬝ᵥ u j := by
  obtain ⟨ν, h1, h2⟩ := h
  obtain ⟨k, rfl⟩ := h_mem_3
  have hk : (k : ℤ) ≠ 0 := by
    rintro hk
    have : k = 0 := by exact_mod_cast hk
    subst this
    simp at hQ
  have h_forall_k_j : ∀ a : ℤ, (((q * k : ℕ) : ℤ) ∣ (k : ℤ) * a ↔ (q : ℤ) ∣ a) := by
    intro a
    push_cast
    rw [mul_comm (q : ℤ), mul_dvd_mul_iff_left hk]
  refine ⟨(k : ℤ) • ν, ?_, fun j hj => ?_⟩
  · rw [smul_dotProduct, smul_eq_mul, h_forall_k_j]
    exact h1
  · rw [smul_dotProduct, smul_eq_mul, h_forall_k_j]
    exact h2 j hj

theorem uniform_modulus_for_finite_family {T : Type} [Finite T] (P : ℕ → T → Prop)
    (bound_monotone_exponent : ∀ q Q t, 0 < q → 0 < Q → q ∣ Q → P q t → P Q t) (h : ∀ t, ∃ q, 0 < q ∧ P q t) :
    ∃ Q, 0 < Q ∧ ∀ t, P Q t := by
  classical
  have := Fintype.ofFinite T
  choose f hf using h
  have hpos : 0 < ∏ t, f t := Finset.prod_pos fun t _ => (hf t).1
  exact ⟨∏ t, f t, hpos, fun t =>
    bound_monotone_exponent (f t) _ t (hf t).1 hpos (Finset.dvd_prod_of_mem _ (Finset.mem_univ t)) (hf t).2⟩

theorem bounded_integer_separation_property_lie_adjugation_intertwining_3 : bounded_integer_separation_property_lie_adjugation_intertwining_2 := by
  intro n
  have hfin : ∀ m : ℕ, Finite {v : Fin m → Fin m → ℤ // ∀ j k, |v j k| ≤ n} := fun m => by
    refine Finite.of_injective (fun v : {v : Fin m → Fin m → ℤ // ∀ j k, |v j k| ≤ n} =>
      fun j k => (⟨v.1 j k, abs_le.1 (v.2 j k)⟩ : Set.Icc (-(n : ℤ)) n)) ?_
    intro a b hab
    apply Subtype.ext
    funext j k
    exact congrArg Subtype.val (congrFun (congrFun hab j) k)
  let T := Σ m : Fin (n + 1), {v : Fin m → Fin m → ℤ // ∀ j k, |v j k| ≤ n} × Set (Fin m) × Fin m
  have : Finite T := by
    have := fun m : Fin (n + 1) => hfin m
    exact inferInstance
  obtain ⟨Q, hQ, cubic_diophantine_bound_for_helper_fn⟩ := uniform_modulus_for_finite_family (T := T)
    (fun q t => t.2.1.1 t.2.2.2 ∉ Submodule.span ℤ (t.2.1.1 '' t.2.2.1) →
      ∃ ν, ¬ (q : ℤ) ∣ ν ⬝ᵥ t.2.1.1 t.2.2.2 ∧ ∀ j ∈ t.2.2.1, (q : ℤ) ∣ ν ⬝ᵥ t.2.1.1 j)
    (fun q Q t hq hQ hd hP hnot => lift_modular_witness_to_multiple _ _ _ q Q hQ hd (hP hnot))
    (fun t => by
      by_cases hnot : t.2.1.1 t.2.2.2 ∈ Submodule.span ℤ (t.2.1.1 '' t.2.2.1)
      · exact ⟨1, one_pos, fun h => absurd hnot h⟩
      · obtain ⟨q, hq, ν, h1, h2⟩ := nonmember_lattice_modular_witness _ _ hnot
        exact ⟨q, hq, fun _ => ⟨ν, h1, fun j hj =>
          h2 _ (Submodule.subset_span (Set.mem_image_of_mem _ hj))⟩⟩)
  refine ⟨Q, hQ, fun m hm v S i boolean_component_weight hi => ?_⟩
  exact cubic_diophantine_bound_for_helper_fn ⟨⟨m, Nat.lt_succ_of_le hm⟩, ⟨v, boolean_component_weight⟩, S, i⟩ hi

end almost_complex_lattice_automorphic.lie_adjugation_intertwining
