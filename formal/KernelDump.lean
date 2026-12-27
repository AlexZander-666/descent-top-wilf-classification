import Lean
import Contract
import Audit
import AllTypes

/- Independently enumerate constants in every audited module, including
   auxiliary declarations. Retain full kernel types with binder information. -/
open Lean Elab Command

set_option maxHeartbeats 4000000 in
run_cmd do
  let env ← getEnv
  let wanted : List String := ["Targets", "Complement", "Transport", "Classification", "Inversion", "Marginals", "MAlgebra", "MSums", "MTransfer", "MPattern", "MSeal", "MSites", "MRight", "MCount", "MGenerate", "Marked", "ZZCore", "ZZPattern", "ZZStat", "ZZValid", "ZZMove", "ZZUnique", "ZZLift", "ZZTwin", "Zhang", "ZYBase", "ZYRule", "ZYSort", "ZYCut", "ZYStep", "ZYPatterns", "ZYAdj", "ZYEmbed", "ZYReflect", "Zhou", "SepEnumerate", "SepBridge", "SepTests", "SepCount4", "SepCount6", "SepCount7", "SepCount8", "SepPairs", "SepTable", "Separation", "Complete", "Scope", "Slice", "Results", "Audit", "Contract", "AllTypes"]
  for modName in wanted do
    let some idx := env.getModuleIdx? modName.toName
      | throwError "absent project module {modName}"
    let data := env.header.moduleData[idx.toNat]!
    let cs := data.constants.qsort (fun a b => Name.lt a.name b.name)
    IO.println s!"MODULE\t{modName}\t{cs.size}"
    for c in cs do
      if c.isUnsafe then throwError "unsafe declaration {c.name}"
      let tag := match c with
        | .axiomInfo _ => "axiom"
        | .defnInfo _ => "def"
        | .thmInfo _ => "theorem"
        | .opaqueInfo _ => "opaque"
        | .ctorInfo _ => "constructor"
        | .recInfo _ => "recursor"
        | .inductInfo _ => "inductive"
        | .quotInfo _ => "quot"
      if tag == "axiom" then throwError "axiom declaration {c.name}"
      let axs ← collectAxioms c.name
      for ax in axs do
        unless [`propext, `Classical.choice, `Quot.sound].contains ax do
          throwError "unexpected dependency {ax} in {c.name}"
      let axNames := String.intercalate "," (axs.toList.map toString)
      let ty := (repr c.type).pretty 10000000
      IO.println s!"DECL\t{modName}\t{tag}\t{c.name}\t{axNames}\t{ty}"
  IO.println "CHECKED"
