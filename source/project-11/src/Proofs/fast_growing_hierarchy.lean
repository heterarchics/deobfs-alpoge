import Proofs.fast_growing_dominance

section

namespace multivariate_polynomial_homogeneous.witt_vector_height_assembly.step_finite_decomposition

def tower_growth_function_number_field_approximation_and_witt_vectors (a b : ℕ) : ℕ := (a + b + 2) ^ (a + 10) ^ 2

def dominates_tower (a : ℕ) (G : ℕ → ℕ) : Prop := Monotone G ∧ ∀ b, tower_growth_function_number_field_approximation_and_witt_vectors a b ≤ G b

def field_lifting_and_implicit_function (a : ℕ) (G G' : ℕ → ℕ) : Prop := dominates_tower a G ∧ ∀ b, G^[9] b ≤ G' b

def fast_growing_hierarchy_witness : Prop := ∀ a : ℕ, dominates_tower a (tower_growth_function_number_field_approximation_and_witt_vectors a) ∧
  (∀ i b, (tower_growth_function_number_field_approximation_and_witt_vectors a)^[i] b ≤ (a + b + 2) ^ (a + 11) ^ (2 * i)) ∧ ∀ G, dominates_tower a G →
    (∀ i j b b', i ≤ j → b ≤ b' → G^[i] b ≤ G^[j] b') ∧
        (∀ i b x e, x ≤ G^[i] b + a + 2 → e ≤ (a + 10) ^ 2 → x ^ e ≤ G^[i + 1] b) ∧
    (∀ i b x y, x ≤ G^[i] b → y ≤ G^[i] b → 1000 * (x + y + x * y + 1) ≤ G^[i + 1] b ∧ G x ≤
        G^[i + 1] b) ∧
    ∀ i G', (∀ b, G^[9 ^ (i + 1)] b ≤ G' b) → field_lifting_and_implicit_function a G^[9 ^ i] G'

end multivariate_polynomial_homogeneous.witt_vector_height_assembly.step_finite_decomposition
