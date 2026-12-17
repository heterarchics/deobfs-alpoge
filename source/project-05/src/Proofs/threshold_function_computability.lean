module
public import Proofs.cubic_height_threshold_bounds
public import Proofs.primitive_recursive_closure_3

@[expose] public section

namespace valuation_height_bounds_4

variable {α : Type} [Primcodable α]

private theorem computable_add_height_and_lattice_definitions {f g : α → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun a => f a + g a :=
  Primrec.nat_add.to_comp.comp hf hg

private theorem computable_mul_height_and_lattice_definitions {f g : α → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun a => f a * g a :=
  Primrec.nat_mul.to_comp.comp hf hg

private theorem computable_opaque_fn_on_product : Computable fun p : ℕ × ℕ => combined_bound_valuation_height_bounds_5_2 p.1 :=
  computability_bundle_holds.1.comp Computable.fst

private theorem opaque_fn2_computable : Computable₂ threshold_K_c :=
  show Computable fun p : ℕ × ℕ => (p.2 + base_exponent_eight) * combined_bound_valuation_height_bounds_5_2 p.1 from
    computable_mul_height_and_lattice_definitions (computable_add_height_and_lattice_definitions Computable.snd (Computable.const _)) computable_opaque_fn_on_product

private theorem opaque_fn2_computable_two : Computable₂ threshold_K_c_seven :=
  show Computable fun p : ℕ × ℕ => (7 * p.2 + base_exponent_eight) * combined_bound_valuation_height_bounds_5_2 p.1 from
    computable_mul_height_and_lattice_definitions
      (computable_add_height_and_lattice_definitions (computable_mul_height_and_lattice_definitions (Computable.const 7) Computable.snd) (Computable.const _))
      computable_opaque_fn_on_product

private theorem computable_of_valuation_height_bounds_5 : Computable₂ threshold_K_E :=
  show Computable fun p : ℕ × ℕ => 2 * (8 * combined_bound_valuation_height_bounds_5_2 p.1 * (2 * p.2 + 20) + 1) + 1 from
    computable_add_height_and_lattice_definitions (computable_mul_height_and_lattice_definitions (Computable.const 2)
      (computable_add_height_and_lattice_definitions (computable_mul_height_and_lattice_definitions (computable_mul_height_and_lattice_definitions (Computable.const 8)
        computable_opaque_fn_on_product)
        (computable_add_height_and_lattice_definitions (computable_mul_height_and_lattice_definitions (Computable.const 2) Computable.snd)
          (Computable.const 20))) (Computable.const 1))) (Computable.const 1)

theorem all_three_threshold_functions_computable : prop_all_three_functions_computable :=
  ⟨opaque_fn2_computable, opaque_fn2_computable_two,
    computable_of_valuation_height_bounds_5⟩

end valuation_height_bounds_4
