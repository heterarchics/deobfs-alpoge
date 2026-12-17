import Proofs.polynomial_vanishing_height
set_option autoImplicit false

namespace hilbert_function_degree_bounds.B.eigenvalue_lattice_bounds
open MvPolynomial height_chain_conjectures bounded_height_framework_2.V.primcodable_structure
open Fintype (card)

theorem multi_poly_index_map {σ τ F : Type} [CommRing F] {e : ℕ} {s : σ → F} {t : τ → F} (f : σ → τ) (i : Function.Injective f) (k : ∀ a, t (f a) = s a) :
    has_small_degree_annihilator e s → has_small_degree_annihilator e t := fun ⟨H, a, b, c⟩ =>
  ⟨rename f H, (map_ne_zero_iff _ (rename_injective f i)).2 a, (trace_ball σ τ e e H H).2.2.2.2.2.2.2.2.2.1 b f, by
    rw [aeval_rename, show t ∘ f = s from funext k, c]⟩

end hilbert_function_degree_bounds.B.eigenvalue_lattice_bounds
