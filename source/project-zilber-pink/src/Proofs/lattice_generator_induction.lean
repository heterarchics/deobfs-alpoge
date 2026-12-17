import Proofs.cartan_matrix_factorization

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.matrix_factorization_inductive
open Matrix Finset
variable {r : ℕ} {A : Matrix (Fin r) (Fin r) ℤ} {ϖ u v m : integer_vector r} {s : Finset (integer_vector r)} {col I : Finset (Fin r)} {i : Fin r}
variable {𝓜 m_set : Set (integer_vector r)} {I' : Fin 2 → Finset (Fin r)} {β : Finset (integer_vector r)} (a : 𝓜 ⊆ m_set) (b : ∀ μ ∈ m_set, μ ∈ 𝓜 ∨ -μ ∈ 𝓜)
include b
theorem pm {P : integer_vector r → Prop} (h : ∀ μ ∈ 𝓜, P μ) (k : ∀ μ, P (-μ) → P μ) : ∀ μ ∈ m_set, P μ :=
  fun μ m => (b μ m).elim (h μ) fun e => k μ (h _ e)
include a
theorem partition_data.pm (t : partition_data A 𝓜 I I' β) : partition_data A m_set I I' β := ⟨t.sub, fun v m => (t.compose_power_map v m).imp_right (And.imp_left fun h =>
  matrix_factorization_inductive.pm b h (by simp)), fun i v => matrix_factorization_inductive.pm b (t.tag_of i v) (by simp), fun v => matrix_factorization_inductive.pm b (t.tr v) fun μ => by
    rw [dotProduct_neg, neg_ne_zero]; exact id, fun i => (t.nd i).imp fun _ => And.imp_left (a ·)⟩
theorem root_system_properties_root_system_killing_form.pm (t : root_system_properties_root_system_killing_form A 𝓜) : root_system_properties_root_system_killing_form A m_set :=
  let ⟨ϖ, s, col, I', β, π, t⟩ := t
  ⟨ϖ, s, col, I', β, π, t.ws, t.matrix_entry_bound_conjTranspose.pm a b, matrix_factorization_inductive.pm b t.mu fun μ ⟨h, n, k⟩ => ⟨by simpa using h, -n - 1, fun i m u v => by
    have := k i m u v
    rw [dotProduct_neg] at this
    omega⟩, t.cd, t.pr, t.cr, fun i => let ⟨n, g, β', c, d⟩ := t.property_downward i
      ⟨n, g, β', c.pm a b, d.eval_shift_hom, d.ex, d.sep, matrix_factorization_inductive.pm b d.iso fun μ => by simp only [dotProduct_neg, neg_inj]; exact id⟩⟩

end almost_complex_lattice_automorphic.matrix_factorization_inductive
