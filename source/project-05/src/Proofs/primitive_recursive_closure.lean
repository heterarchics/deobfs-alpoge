module
public import Proofs.factorial_growth_bound_2

@[expose] public section

namespace bounded_height_framework.squarefree_gap_density.equal_sums_powers_main

namespace prop_primrec_computability

private theorem primrec_add_primitive_recursive_closure {α : Type*} [Primcodable α] {f g : α → ℕ} (hf : Primrec f)
    (hg : Primrec g) : Primrec (fun x => f x + g x) :=
  Primrec.nat_add.comp hf hg

private theorem primrec_mul_primitive_recursive_closure {α : Type*} [Primcodable α] {f g : α → ℕ} (hf : Primrec f)
    (hg : Primrec g) : Primrec (fun x => f x * g x) :=
  Primrec.nat_mul.comp hf hg

private theorem primrec_cube {α : Type*} [Primcodable α] {f : α → ℕ} (hf : Primrec f) :
    Primrec (fun x => f x ^ 3) :=
  (primrec_mul_primitive_recursive_closure (primrec_mul_primitive_recursive_closure hf hf) hf).of_eq fun x => by ring

private theorem primrec_square {α : Type*} [Primcodable α] {f : α → ℕ} (hf : Primrec f) :
    Primrec (fun x => f x ^ 2) :=
  (primrec_mul_primitive_recursive_closure hf hf).of_eq fun x => by ring

private theorem primrec_succ {α : Type*} [Primcodable α] {f : α → ℕ} (hf : Primrec f) :
    Primrec (fun x => f x + 1) :=
  primrec_add_primitive_recursive_closure hf (Primrec.const 1)

end prop_primrec_computability

open prop_primrec_computability in
theorem primitive_recursive_computability_main_result : prop_primrec_computability := by
  refine ⟨?_, ?_⟩
  · have first_map_eq : Primrec (fun p : ℕ × ℕ => p.1) := Primrec.fst
    have h_second_in_k0 : Primrec (fun p : ℕ × ℕ => p.2) := Primrec.snd
    exact primrec_add_primitive_recursive_closure (primrec_succ h_second_in_k0)
      (primrec_mul_primitive_recursive_closure (Primrec.const 2400)
        (primrec_square (primrec_mul_primitive_recursive_closure (primrec_succ first_map_eq) (primrec_cube h_second_in_k0))))
  · have first_map_eq : Primrec (fun p : ℕ × ℕ × ℕ => p.1) := Primrec.fst
    have hbase : Primrec (fun p : ℕ × ℕ × ℕ => p.2.1) := Primrec.fst.comp Primrec.snd
    have hshift : Primrec (fun p : ℕ × ℕ × ℕ => p.2.2) := Primrec.snd.comp Primrec.snd
    exact primrec_add_primitive_recursive_closure hshift
      (primrec_mul_primitive_recursive_closure (Primrec.const 2)
        (primrec_mul_primitive_recursive_closure (primrec_mul_primitive_recursive_closure (primrec_succ first_map_eq) (primrec_cube hshift))
          (primrec_square hbase)))

end bounded_height_framework.squarefree_gap_density.equal_sums_powers_main
