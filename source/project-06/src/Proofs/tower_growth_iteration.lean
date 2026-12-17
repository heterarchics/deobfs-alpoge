module
public import Proofs.growth_hierarchy_axioms

@[expose] public section

namespace bounded_height_framework.V.four_distinct_indices

private lemma le_round_up (a b : ℕ) : a + b + 2 ≤ tower_growth_function_number_field_approximation_and_witt_vectors a b := by
  unfold tower_growth_function_number_field_approximation_and_witt_vectors
  calc a + b + 2 = (a + b + 2) ^ 1 := (pow_one _).symm
    _ ≤ (a + b + 2) ^ (a + 10) ^ 2 :=
      Nat.pow_le_pow_right (by omega) (Nat.one_le_pow _ _ (by omega))

private lemma iterated_function_monotone (a : ℕ) : Monotone (tower_growth_function_number_field_approximation_and_witt_vectors a) := fun _ _ h =>
  Nat.pow_le_pow_left (by omega) _

private lemma iterate_upper_bound_number_field_approximation_and_witt_vectors (a b : ℕ) :
    ∀ i, a + 2 + (tower_growth_function_number_field_approximation_and_witt_vectors a)^[i] b ≤ (a + b + 2) ^ (a + 11) ^ (2 * i)
  | 0 => by simp; omega
  | i + 1 => by
    have ih := iterate_upper_bound_number_field_approximation_and_witt_vectors a b i
    have hN : 2 ≤ a + b + 2 := by omega
    have hE : 1 ≤ (a + 11) ^ (2 * i) := Nat.one_le_pow _ _ (by omega)
    have hM : (tower_growth_function_number_field_approximation_and_witt_vectors a)^[i + 1] b ≤ (a + b + 2) ^ ((a + 11) ^ (2 * i) * (a + 10) ^ 2) := by
      rw [Function.iterate_succ_apply', pow_mul]
      exact Nat.pow_le_pow_left (by omega) _
    have hk : 1 ≤ (a + 11) ^ (2 * i) * (a + 10) ^ 2 :=
      Nat.one_le_iff_ne_zero.mpr (by positivity)
    have hM2 : 2 ≤ (a + b + 2) ^ ((a + 11) ^ (2 * i) * (a + 10) ^ 2) :=
      hN.trans ((pow_one _).symm.le.trans (Nat.pow_le_pow_right (by omega) hk))
    have exp_nilpotent_intertiner : (a + 11) ^ (2 * i) * (a + 10) ^ 2 + 1 ≤ (a + 11) ^ (2 * (i + 1)) := by
      rw [show 2 * (i + 1) = 2 * i + 2 by ring, pow_add]
      nlinarith
    calc a + 2 + (tower_growth_function_number_field_approximation_and_witt_vectors a)^[i + 1] b
        ≤ (a + b + 2) + (a + b + 2) ^ ((a + 11) ^ (2 * i) * (a + 10) ^ 2) := by omega
      _ ≤ (a + b + 2) ^ ((a + 11) ^ (2 * i) * (a + 10) ^ 2) * (a + b + 2) := by nlinarith
      _ = (a + b + 2) ^ ((a + 11) ^ (2 * i) * (a + 10) ^ 2 + 1) := (pow_succ _ _).symm
      _ ≤ (a + b + 2) ^ (a + 11) ^ (2 * (i + 1)) := Nat.pow_le_pow_right (by omega) exp_nilpotent_intertiner

namespace dominates_tower

variable {a : ℕ} {G : ℕ → ℕ}

private lemma graph_contains_identity (hG : dominates_tower a G) : id ≤ G := fun b =>
  (by omega : b ≤ a + b + 2).trans ((le_round_up a b).trans (hG.2 b))

private lemma iterate_monotone_field_jacobian_criterion_main (hG : dominates_tower a G) {i j b b' : ℕ} (hij : i ≤ j) (hb : b ≤ b') :
    G^[i] b ≤ G^[j] b' :=
  (hG.1.iterate i hb).trans (Function.monotone_iterate_of_id_le hG.graph_contains_identity hij b')

private lemma two_pow_q_le_C (hG : dominates_tower a G) {i b x e : ℕ} (hx : x ≤ G^[i] b + a + 2)
    (he : e ≤ (a + 10) ^ 2) : x ^ e ≤ G^[i + 1] b := by
  rw [Function.iterate_succ_apply']
  calc x ^ e ≤ (a + G^[i] b + 2) ^ e := Nat.pow_le_pow_left (by omega) e
    _ ≤ (a + G^[i] b + 2) ^ (a + 10) ^ 2 := Nat.pow_le_pow_right (by omega) he
    _ ≤ G (G^[i] b) := hG.2 _

private lemma entropy_subadditive (hG : dominates_tower a G) {i b x y : ℕ} (hx : x ≤ G^[i] b) (hy : y ≤ G^[i] b) :
    1000 * (x + y + x * y + 1) ≤ G^[i + 1] b := by
  have h1 : x + y + x * y + 1 ≤ (G^[i] b + 2) ^ 2 := by nlinarith
  have h2 : 1000 ≤ (G^[i] b + 2) ^ 10 :=
    (by norm_num : 1000 ≤ 2 ^ 10).trans (Nat.pow_le_pow_left (by omega) 10)
  calc 1000 * (x + y + x * y + 1) ≤ (G^[i] b + 2) ^ 10 * (G^[i] b + 2) ^ 2 :=
        Nat.mul_le_mul h2 h1
    _ = (G^[i] b + 2) ^ 12 := by ring
    _ ≤ G^[i + 1] b := hG.two_pow_q_le_C (by omega)
        ((by norm_num : 12 ≤ 10 ^ 2).trans (Nat.pow_le_pow_left (by omega) 2))

private lemma iterate_G_composes_fast_growth (hG : dominates_tower a G) {i : ℕ} {G' : ℕ → ℕ}
    (h : ∀ b, G^[9 ^ (i + 1)] b ≤ G' b) : field_lifting_and_implicit_function a G^[9 ^ i] G' := by
  refine ⟨⟨hG.1.iterate _, fun b => (hG.2 b).trans ?_⟩, fun b => ?_⟩
  · simpa using Function.monotone_iterate_of_id_le hG.graph_contains_identity (Nat.one_le_pow i 9 (by omega)) b
  · rw [← Function.iterate_mul, ← pow_succ]
    exact h b

end dominates_tower

theorem growth_hierarchy_axioms_instance : growth_hierarchy_axioms_number_field_approximation_and_witt_vectors := fun a =>
  ⟨⟨iterated_function_monotone a, fun _ => le_rfl⟩,
    fun i b => (by omega : (tower_growth_function_number_field_approximation_and_witt_vectors a)^[i] b ≤ a + 2 + (tower_growth_function_number_field_approximation_and_witt_vectors a)^[i] b).trans
      (iterate_upper_bound_number_field_approximation_and_witt_vectors a b i),
    fun _ hG => ⟨fun _ _ _ _ hij hb => hG.iterate_monotone_field_jacobian_criterion_main hij hb,
      fun _ _ _ _ hx he => hG.two_pow_q_le_C hx he,
      fun _ _ _ _ hx hy => ⟨hG.entropy_subadditive hx hy, by
        rw [Function.iterate_succ_apply']
        exact hG.1 hx⟩,
      fun _ _ h => hG.iterate_G_composes_fast_growth h⟩⟩

end bounded_height_framework.V.four_distinct_indices
