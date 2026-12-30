module

public import Foundation.Isogeny.SQIsign.Base.Small

/-!
# Full odd torsion for all three SQIsign parameters

The witnesses below are auxiliary points on y² = x³ + x. Their
coordinates are checked independently of the published two-power basis.
For a point (x,y) over the prime field the second witness is (-x,iy).
-/

@[expose] public section

namespace SQIsign.Base

open Isogeny Isogeny.Modulus Hints

namespace LI

/-- Auxiliary points for the odd cofactor of category I. -/
def witnesses : Small.Witness :=
  let x := words [0x00000012, 0x80256519, 0xce338e39, 0x7ea250df, 0x603b7567, 0x544f9dfa,
      0xd3c684c8, 0xddd8661e, 0x45c7aa39, 0xc41e406f, 0x1d2bc84d]
  let y := words [0x00000014, 0xfb761eda, 0xef242d69, 0x036963e4, 0xa614dfe7, 0x4da0eef8,
      0x8342289c, 0x3e1269ac, 0x66c4b54d, 0xc4684694, 0x56f2f460]
  ⟨((x, 0), (y, 0)), ((levelI.p - x, 0), (0, y))⟩

set_option maxRecDepth 20000 in
theorem odd_checked : Small.check levelI.p 3 witnesses = true := by
  decide +kernel

theorem odd_basis : Nonempty (SIDH.Basis (Points (0 : K levelI.p)) 3) :=
  Small.sound odd_checked

end LI

namespace LIII

/-- Auxiliary points for the odd cofactor of category III. -/
def witnesses : Small.Witness :=
  let x := words [0x00589b58, 0x33a37d88, 0xb0958755, 0xd1c30a55, 0xff5f715b, 0xc3a5f433,
      0x180aeb4f, 0xc15fcff8, 0x390e64f2, 0xc1798069, 0x9d494ffa, 0x310480b5,
      0xf0bd054f, 0xe40bfb37, 0x0d82a8b1, 0x8477a52d]
  let y := words [0x00dc3c8e, 0xe26929d7, 0xb64bdb40, 0x57bbbba4, 0xec292434, 0xef5489c1,
      0x600bfbbd, 0x9f5dd11f, 0xeebe768c, 0xcbb6bd2c, 0xab53a06e, 0x613ded7c,
      0x6d3af301, 0xc52d7a3a, 0x24062f0f, 0xe92a815a]
  ⟨((x, 0), (y, 0)), ((levelIII.p - x, 0), (0, y))⟩

set_option maxRecDepth 20000 in
theorem odd_checked : Small.check levelIII.p 27 witnesses = true := by
  decide +kernel

theorem odd_basis : Nonempty (SIDH.Basis (Points (0 : K levelIII.p)) 27) :=
  Small.sound odd_checked

end LIII

namespace LV

/-- Auxiliary points for the odd cofactor of category V. -/
def witnesses : Small.Witness :=
  let x := words [0x0bb95fd1, 0x030b19eb, 0x33a15315, 0xe2a1c01b, 0xda1b8b2e, 0x618208cd,
      0x2df5f0ad, 0x2a7e11d4, 0xb24f3849, 0xc74aae24, 0x094bf937, 0x5d6bd613,
      0xd5f18d5c, 0xaa796031, 0x594597d1, 0xb0ad33bf, 0xceecc463, 0xcc7b8027,
      0xb493a001, 0xa309c723, 0xdb84cde4]
  let y := words [0x07eb26ba, 0x20543dde, 0xdcf14b7e, 0xf0d8b829, 0x50f9bca0, 0x5804c380,
      0xc466501e, 0x545288b4, 0x0f19b84e, 0xfe266816, 0xaebe0fd8, 0x649ce283,
      0x6ba7a2af, 0x0f6aa427, 0xd3070562, 0x6df06f55, 0x17303f8b, 0x0e663f6b,
      0xd9f2a6a0, 0xd71e15bd, 0xe42e6a8d]
  ⟨((x, 0), (y, 0)), ((levelV.p - x, 0), (0, y))⟩

set_option maxRecDepth 20000 in
theorem odd_checked : Small.check levelV.p 17 witnesses = true := by
  decide +kernel

theorem odd_basis : Nonempty (SIDH.Basis (Points (0 : K levelV.p)) 17) :=
  Small.sound odd_checked

end LV

end SQIsign.Base
